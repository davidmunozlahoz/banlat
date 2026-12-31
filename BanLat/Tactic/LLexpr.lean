import BanLat.LLexpr
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.Util.Qq

/-!
# The `llarith` and `llarith_reduce` tactics

`llarith` proves lattice-linear identities and non-strict inequalities in vector
lattices by reducing them to the corresponding statement over `ℝ`. It quotes the
goal as an `LLexpr`, proves the real identity by expanding lattice operations to
`max` and `min` and splitting cases, and transfers the result back with
`LLexpr.vanishes_of_vanishes_real`.

`llarith_reduce` performs the same transfer and introduces one real variable per
atom, named `r₀`, `r₁`, … by default. After using it, the goal becomes the
corresponding equality or inequality over `ℝ`. Unlike `llarith`, it leaves this
goal for the user to prove. The tactic also accepts custom variable names:
`llarith_reduce a b` names the first two variables `a` and `b`; any remaining
variables receive default names.

The supported expression language consists of vector-valued atoms, `0`, addition,
subtraction, negation, real scalar multiplication, `⊔`, `⊓`, positive parts,
negative parts, and absolute values. A goal `a ≤ b` is handled as the equivalent
lattice-linear identity `a ⊔ b = b`. Local hypotheses of the form `0 ≤ x`,
`x ≤ 0`, `0 < x`, and `x < 0` are used when `x` is one of the quoted atoms.
-/

namespace LLexpr

open Lean Meta Elab Tactic Qq

namespace Tactic

/-- A quoted lattice-linear expression whose coefficients are elaborated Lean expressions.

Unsupported vector-valued subterms are represented by `var`; they are treated as
atomic variables in the real identity check. -/
inductive Quoted where
  /-- The constant zero expression. -/
  | zero
  /-- A vector-valued atom, represented by its index in the collected atom list. -/
  | var (idx : Nat)
  /-- Addition of quoted expressions. -/
  | add (lhs rhs : Quoted)
  /-- Subtraction of quoted expressions. -/
  | sub (lhs rhs : Quoted)
  /-- Negation of a quoted expression. -/
  | neg (arg : Quoted)
  /-- Real scalar multiplication of a quoted expression. -/
  | smul (coeff : Expr) (arg : Quoted)
  /-- Supremum of quoted expressions. -/
  | sup (lhs rhs : Quoted)
  /-- Infimum of quoted expressions. -/
  | inf (lhs rhs : Quoted)
  /-- Positive part of a quoted expression. -/
  | posPart (arg : Quoted)
  /-- Negative part of a quoted expression. -/
  | negPart (arg : Quoted)
  /-- Absolute value of a quoted expression. -/
  | abs (arg : Quoted)
  deriving BEq

/-- The sign information about a quoted atom that `llarith` can use. -/
inductive AtomSign where
  /-- No usable sign information was found. -/
  | unknown
  /-- The atom is known to be non-negative. -/
  | nonneg
  /-- The atom is known to be non-positive. -/
  | nonpos
  deriving BEq, Inhabited

/-- Sign information for an atom, together with a proof of the corresponding weak inequality. -/
structure AtomSignInfo where
  /-- Whether the atom is known to be non-negative or non-positive. -/
  sign : AtomSign
  /-- A proof of `0 ≤ x` in the non-negative case, or `x ≤ 0` in the non-positive case. -/
  proof : Expr

/-- State threaded through quotation: the distinct vector-valued atoms already found. -/
structure QuoteState where
  /-- The vector-valued atoms, in the order used for the generated `Fin n → X` tuple. -/
  atoms : Array Expr := #[]

/-- The monad used while quoting a goal into an `LLexpr`. -/
abbrev QuoteM := StateT QuoteState TacticM

/-- Report that the current target is outside the goal shapes supported by `llarith`. -/
def throwUnsupportedTarget : TacticM α :=
  throwError "llarith only supports equality and non-strict inequality goals"

/-- Syntactic comparison of vector-valued atoms, ignoring metadata. -/
def sameAtom (x y : Expr) : Bool :=
  x.consumeMData == y.consumeMData

/-- Return the index of an atom, adding it to the quotation state if it is new. -/
def registerAtom (e : Expr) : QuoteM Nat := do
  let e := e.consumeMData
  let atoms := (← get).atoms
  for h : i in [:atoms.size] do
    if sameAtom e atoms[i] then
      return i
  modify fun s => { s with atoms := s.atoms.push e }
  return atoms.size

/-- Return the index of an already collected atom, if any. -/
def findAtom? (atoms : Array Expr) (e : Expr) : Option Nat :=
  Id.run do
    let e := e.consumeMData
    for h : i in [:atoms.size] do
      if sameAtom e atoms[i] then
        return some i
    return none

/-- Test whether an expression is definitionally the zero element of the given type. -/
def isZeroOfType (type e : Expr) : TacticM Bool := do
  let z ← mkAppOptM ``OfNat.ofNat #[some type, some (mkNatLit 0), none]
  withReducible <| isDefEq e z

/-- Test whether an elaborated type expression is definitionally `ℝ`. -/
def isRealType (type : Expr) : TacticM Bool := do
  withReducible <| isDefEq type q(ℝ)

/-- Quote a vector-valued expression as a lattice-linear expression.

Recognized syntax is translated to the corresponding `Quoted` constructor. Any
other vector-valued subterm is registered as an atomic variable. -/
partial def quoteExpr (type : Expr) (e : Expr) : QuoteM Quoted := do
  if ← liftM <| isZeroOfType type e then
    return .zero
  let e := e.consumeMData
  let args := e.getAppArgs
  let some declName := e.getAppFn.constName?
    | return .var (← registerAtom e)
  match declName with
  | ``HAdd.hAdd =>
      if h : args.size = 6 then
        return .add (← quoteExpr type args[4]) (← quoteExpr type args[5])
      else
        return .var (← registerAtom e)
  | ``HSub.hSub =>
      if h : args.size = 6 then
        return .sub (← quoteExpr type args[4]) (← quoteExpr type args[5])
      else
        return .var (← registerAtom e)
  | ``Neg.neg =>
      if h : args.size = 3 then
        return .neg (← quoteExpr type args[2])
      else
        return .var (← registerAtom e)
  | ``HSMul.hSMul =>
      if h : args.size = 6 then
        if ← liftM <| isRealType args[0] then
          return .smul args[4] (← quoteExpr type args[5])
        else
          return .var (← registerAtom e)
      else
        return .var (← registerAtom e)
  | ``Max.max =>
      if h : args.size = 4 then
        return .sup (← quoteExpr type args[2]) (← quoteExpr type args[3])
      else
        return .var (← registerAtom e)
  | ``Min.min =>
      if h : args.size = 4 then
        return .inf (← quoteExpr type args[2]) (← quoteExpr type args[3])
      else
        return .var (← registerAtom e)
  | ``PosPart.posPart =>
      if h : args.size = 3 then
        return .posPart (← quoteExpr type args[2])
      else
        return .var (← registerAtom e)
  | ``NegPart.negPart =>
      if h : args.size = 3 then
        return .negPart (← quoteExpr type args[2])
      else
        return .var (← registerAtom e)
  | ``abs =>
      if h : args.size = 4 then
        return .abs (← quoteExpr type args[3])
      else
        return .var (← registerAtom e)
  | _ =>
      return .var (← registerAtom e)

/-- Replace atoms with sign-parametrized expressions when a sign hypothesis is available.

For a non-negative atom `x`, the real side uses `x⁺`; for a non-positive atom,
it uses `-(-x)⁺`. After transfer, the original sign hypothesis rewrites these
expressions back to `x`. -/
partial def Quoted.applySigns (signs : Array AtomSign) : Quoted → Quoted
  | .zero => .zero
  | .var idx =>
      match signs[idx]? with
      | some .nonneg => .sup (.var idx) .zero
      | some .nonpos => .smul q((-1 : ℝ)) (.sup (.smul q((-1 : ℝ)) (.var idx)) .zero)
      | _ => .var idx
  | .add lhs rhs => .add (lhs.applySigns signs) (rhs.applySigns signs)
  | .sub lhs rhs => .sub (lhs.applySigns signs) (rhs.applySigns signs)
  | .neg arg => .neg (arg.applySigns signs)
  | .smul coeff arg => .smul coeff (arg.applySigns signs)
  | .sup lhs rhs => .sup (lhs.applySigns signs) (rhs.applySigns signs)
  | .inf lhs rhs => .inf (lhs.applySigns signs) (rhs.applySigns signs)
  | .posPart arg => .posPart (arg.applySigns signs)
  | .negPart arg => .negPart (arg.applySigns signs)
  | .abs arg => .abs (arg.applySigns signs)

/-- Test whether an elaborated scalar coefficient is definitionally `-1`. -/
def isNegOneCoeff (coeff : Expr) : TacticM Bool := do
  withReducible <| isDefEq coeff q((-1 : ℝ))

/-- Remove simple redundancies introduced while quoting and applying signs. -/
partial def Quoted.simplify : Quoted → TacticM Quoted
  | .zero => return .zero
  | .var idx => return .var idx
  | .add lhs rhs => do
      let lhs ← lhs.simplify
      let rhs ← rhs.simplify
      match lhs, rhs with
      | .zero, rhs => return rhs
      | lhs, .zero => return lhs
      | _, _ => return .add lhs rhs
  | .sub lhs rhs => return .sub (← lhs.simplify) (← rhs.simplify)
  | .neg arg => return .neg (← arg.simplify)
  | .smul coeff arg => do
      let arg ← arg.simplify
      match arg with
      | .zero => return .zero
      | .smul coeff' arg' =>
          if (← isNegOneCoeff coeff) && (← isNegOneCoeff coeff') then
            return arg'
          else
            return .smul coeff arg
      | _ => return .smul coeff arg
  | .sup lhs rhs => do
      let lhs ← lhs.simplify
      let rhs ← rhs.simplify
      if lhs == rhs then
        return lhs
      else
        match lhs, rhs with
        | .sup a b, rhs =>
            if a == rhs || b == rhs then return lhs else return .sup lhs rhs
        | lhs, .sup a b =>
            if a == lhs || b == lhs then return rhs else return .sup lhs rhs
        | _, _ => return .sup lhs rhs
  | .inf lhs rhs => do
      let lhs ← lhs.simplify
      let rhs ← rhs.simplify
      if lhs == rhs then
        return lhs
      else
        match lhs, rhs with
        | .inf a b, rhs =>
            if a == rhs || b == rhs then return lhs else return .inf lhs rhs
        | lhs, .inf a b =>
            if a == lhs || b == lhs then return rhs else return .inf lhs rhs
        | _, _ => return .inf lhs rhs
  | .posPart arg => return .posPart (← arg.simplify)
  | .negPart arg => return .negPart (← arg.simplify)
  | .abs arg => return .abs (← arg.simplify)

/-- Convert an array of optional sign information to the sign array used by quotation. -/
def AtomSignInfo.toSigns (infos : Array (Option AtomSignInfo)) : Array AtomSign :=
  infos.map fun info => info.map (·.sign) |>.getD .unknown

/-- If a proposition gives sign information about a collected atom, return that information. -/
def signFromHyp? (type : Expr) (atoms : Array Expr) (proof prop : Expr) :
    TacticM (Option (Nat × AtomSignInfo)) := do
  let prop ← instantiateMVars prop
  let propWhnf ← whnf prop
  let parseRel (strict : Bool) (relType lhs rhs : Expr) :
      TacticM (Option (Nat × AtomSignInfo)) := do
      unless ← withReducible (isDefEq relType type) do
        return none
      let weakProof ← if strict then mkAppM ``le_of_lt #[proof] else pure proof
      if ← isZeroOfType type lhs then
        return (findAtom? atoms rhs).map fun idx =>
          (idx, { sign := .nonneg, proof := weakProof })
      else if ← isZeroOfType type rhs then
        return (findAtom? atoms lhs).map fun idx =>
          (idx, { sign := .nonpos, proof := weakProof })
      else
        return none
  match propWhnf.le? <|> prop.le? with
  | some (relType, lhs, rhs) => parseRel false relType lhs rhs
  | none =>
      match propWhnf.lt? <|> prop.lt? with
      | some (relType, lhs, rhs) => parseRel true relType lhs rhs
      | none => return none

/-- Collect atom-level sign information from the local context. -/
def collectAtomSigns (type : Expr) (atoms : Array Expr) :
    TacticM (Array (Option AtomSignInfo)) := do
  let mut signs : Array (Option AtomSignInfo) := Array.replicate atoms.size none
  for localDecl in ← getLCtx do
    unless localDecl.isImplementationDetail do
      let hyp := mkFVar localDecl.fvarId
      if let some (idx, info) ← signFromHyp? type atoms hyp localDecl.type then
        if (signs[idx]?).join.isNone then
          signs := signs.set! idx (some info)
  return signs

/-- Add the weak inequalities extracted from sign hypotheses to the local context. -/
def assertAtomSignFacts (infos : Array (Option AtomSignInfo)) : TacticM Unit := do
  for h : i in [:infos.size] do
    if let some info := infos[i] then
      let proof ← instantiateMVars info.proof
      let proofType ← inferType proof
      let signName := (`llarith_sign).appendIndexAfter i
      let (_, goal) ← (← (← getMainGoal).assert signName proofType proof).intro1P
      setGoals [goal]

/-- Build a closed expression for the `idx`th element of `Fin arity`. -/
def mkFinExpr (idx arity : Nat) (_hidx : idx < arity) : Expr :=
  have idxExpr : Q(ℕ) := mkNatLitQ idx
  have arityExpr : Q(ℕ) := mkNatLitQ arity
  have hdec : decide ($idxExpr < $arityExpr) =Q true := ⟨⟩
  (q(⟨$idxExpr, of_decide_eq_true $hdec⟩) : Q(Fin $arityExpr))

/-- Convert quoted syntax into the corresponding formal `LLexpr`. -/
partial def Quoted.toLLexpr (arity : Nat) : Quoted → TacticM Expr
  | .zero =>
      mkAppOptM ``LLexpr.zero #[some (mkNatLit arity)]
  | .var idx =>
      if hidx : idx < arity then
        mkAppM ``LLexpr.var #[mkFinExpr idx arity hidx]
      else
        throwError "llarith internal error: variable index out of bounds"
  | .add lhs rhs => do
      mkAppM ``LLexpr.add #[← lhs.toLLexpr arity, ← rhs.toLLexpr arity]
  | .sub lhs rhs => do
      mkAppM ``LLexpr.add #[← lhs.toLLexpr arity,
        ← mkAppM ``LLexpr.smul #[q((-1 : ℝ)), ← rhs.toLLexpr arity]]
  | .neg arg => do
      mkAppM ``LLexpr.smul #[q((-1 : ℝ)), ← arg.toLLexpr arity]
  | .smul coeff arg => do
      mkAppM ``LLexpr.smul #[coeff, ← arg.toLLexpr arity]
  | .sup lhs rhs => do
      mkAppM ``LLexpr.sup #[← lhs.toLLexpr arity, ← rhs.toLLexpr arity]
  | .inf lhs rhs => do
      mkAppM ``LLexpr.inf #[← lhs.toLLexpr arity, ← rhs.toLLexpr arity]
  | .posPart arg => do
      mkAppM ``LLexpr.sup #[← arg.toLLexpr arity,
        ← mkAppOptM ``LLexpr.zero #[some (mkNatLit arity)]]
  | .negPart arg => do
      mkAppM ``LLexpr.sup
        #[← mkAppM ``LLexpr.smul #[q((-1 : ℝ)), ← arg.toLLexpr arity],
          ← mkAppOptM ``LLexpr.zero #[some (mkNatLit arity)]]
  | .abs arg => do
      let argE ← arg.toLLexpr arity
      mkAppM ``LLexpr.sup #[argE, ← mkAppM ``LLexpr.smul #[q((-1 : ℝ)), argE]]

/-- Interpret quoted syntax over `ℝ`, retaining its user-facing operations. -/
partial def Quoted.toRealExpr (r : Expr) (arity : Nat) : Quoted → TacticM Expr
  | .zero => pure q((0 : ℝ))
  | .var idx =>
      if hidx : idx < arity then
        whnf (mkApp r (mkFinExpr idx arity hidx))
      else
        throwError "llarith internal error: variable index out of bounds"
  | .add lhs rhs => do
      mkAppM ``HAdd.hAdd #[← lhs.toRealExpr r arity, ← rhs.toRealExpr r arity]
  | .sub lhs rhs => do
      mkAppM ``HSub.hSub #[← lhs.toRealExpr r arity, ← rhs.toRealExpr r arity]
  | .neg arg => do
      mkAppM ``Neg.neg #[← arg.toRealExpr r arity]
  | .smul coeff arg => do
      mkAppM ``HMul.hMul #[coeff, ← arg.toRealExpr r arity]
  | .sup lhs rhs => do
      mkAppM ``Max.max #[← lhs.toRealExpr r arity, ← rhs.toRealExpr r arity]
  | .inf lhs rhs => do
      mkAppM ``Min.min #[← lhs.toRealExpr r arity, ← rhs.toRealExpr r arity]
  | .posPart arg => do
      mkAppM ``PosPart.posPart #[← arg.toRealExpr r arity]
  | .negPart arg => do
      mkAppM ``NegPart.negPart #[← arg.toRealExpr r arity]
  | .abs arg => do
      mkAppM ``_root_.abs #[← arg.toRealExpr r arity]

/-- Build the finite tuple of vector-valued atoms used to evaluate the quoted `LLexpr`s.

The tuple is emitted as a `PiFin` literal so that the final simplification step
can unfold each variable lookup. -/
def mkFinFun (type : Expr) (atoms : Array Expr) : MetaM Expr := do
  let .sort u ← whnf (← inferType type)
    | throwError "llarith internal error: expected a type{indentExpr type}"
  let some v := u.dec
    | throwError "llarith only supports targets in Type"
  have α : Q(Type v) := type
  let atoms : Array Q($α) := atoms.map fun atom => atom
  if h : atoms.isEmpty then
    return q(Fin.elim0 : Fin 0 → $α)
  else
    return PiFin.mkLiteralQ (α := α) fun i => atoms[i]

/-- Prove the generated real vanishing statement.

After introducing the real variables, this unfolds `LLexpr.eval` and first tries
`grind` on the real lattice expression. If that does not close the goal, it
falls back to expanding `max` and `min`, splitting cases, and closing the
resulting arithmetic goals with `linarith` or `nlinarith`. -/
def proveRealVanishes (hreal : MVarId) : TacticM Unit := do
  let savedGoals ← getGoals
  setGoals [hreal]
  try
    evalTactic (← `(tactic|
      intro r;
      simp only [LLexpr.eval_zero, LLexpr.eval_var, LLexpr.eval_add, LLexpr.eval_smul,
        LLexpr.eval_sup, LLexpr.eval_inf, smul_eq_mul];
      first
        | grind
        | (simp only [sup_eq_maxDefault, inf_eq_minDefault, max_def, min_def];
           (repeat' split_ifs);
           all_goals first
             | linarith
             | nlinarith)))
  catch ex =>
    setGoals savedGoals
    throwError "llarith failed to prove the associated real identity\n{ex.toMessageData}"
  let remaining ← getGoals
  unless remaining.isEmpty do
    setGoals savedGoals
    throwError "llarith failed to close the associated real identity"
  setGoals savedGoals

/-- Transfer a quoted real identity back to the original vector-lattice goal.

If `asLe` is true, the quoted equality has the form `lhs ⊔ rhs = rhs` and is
post-processed as a proof of `lhs ≤ rhs`. -/
def closeByTransfer (type : Expr) (lhsQ rhsQ : Quoted) (atoms : Array Expr)
    (asLe hasSigns auto : Bool) :
    TacticM Unit := do
  let arity := atoms.size
  let lhsE ← instantiateMVars (← lhsQ.toLLexpr arity)
  let rhsE ← instantiateMVars (← rhsQ.toLLexpr arity)
  let transferLhsE ← if asLe then mkAppM ``LLexpr.sup #[lhsE, rhsE] else pure lhsE
  let tuple ← mkFinFun type atoms
  let diffE ← instantiateMVars (← mkAppM ``LLexpr.add
    #[transferLhsE, ← mkAppM ``LLexpr.smul #[q((-1 : ℝ)), rhsE]])
  let hrealType ← mkAppM ``LLexpr.Vanishes #[q(ℝ), diffE]
  let (hreal, scalarGoal) ← if auto then do
    let hreal ← mkFreshExprMVar hrealType .syntheticOpaque `llarith_real
    proveRealVanishes hreal.mvarId!
    pure (← instantiateMVars hreal, none)
  else do
    let finType ← mkAppM ``Fin #[mkNatLit arity]
    let rType ← mkArrow finType q(ℝ)
    let scalarDecls := (Array.range arity).map fun i =>
      (Name.mkSimple s!"r{i.toSubscriptString}", q(ℝ))
    let scalarType ← withLocalDeclsDND scalarDecls fun scalars => do
      let r ← mkFinFun q(ℝ) scalars
      let lhs ← lhsQ.toRealExpr r arity
      let rhs ← rhsQ.toRealExpr r arity
      let relation ← if asLe then mkAppM ``LE.le #[lhs, rhs] else mkEq lhs rhs
      mkForallFVars scalars relation
    let hscalar ← mkFreshExprMVar scalarType .syntheticOpaque `llarith_scalar
    let scalarProof ← withLocalDeclD `r rType fun r => do
      let args := (Array.finRange arity).map fun i => mkApp r (mkFinExpr i.val arity i.isLt)
      mkLambdaFVars #[r] (mkAppN hscalar args)
    let scalarProofType ← inferType scalarProof
    let hreal ← mkFreshExprMVar hrealType .syntheticOpaque `llarith_real
    let savedGoals ← getGoals
    let scalarName := `llarith_scalar_fact
    let (_, goal) ←
      (← hreal.mvarId!.assert scalarName scalarProofType scalarProof).intro1P
    setGoals [goal]
    let scalarIdent := mkIdent scalarName
    if asLe then
      evalTactic (← `(tactic|
        intro r;
        simpa only [LLexpr.eval_zero, LLexpr.eval_var, LLexpr.eval_add,
          LLexpr.eval_smul, LLexpr.eval_sup, LLexpr.eval_inf,
          neg_one_smul, smul_eq_mul, neg_one_mul, sub_eq_add_neg, abs,
          posPart_def, negPart_def] using
          sub_eq_zero.mpr (sup_eq_right.mpr ($scalarIdent r))))
    else
      evalTactic (← `(tactic|
        intro r;
        simpa only [LLexpr.eval_zero, LLexpr.eval_var, LLexpr.eval_add,
          LLexpr.eval_smul, LLexpr.eval_sup, LLexpr.eval_inf,
          neg_one_smul, smul_eq_mul, neg_one_mul, sub_eq_add_neg, abs,
          posPart_def, negPart_def] using
          sub_eq_zero.mpr ($scalarIdent r)))
    setGoals savedGoals
    pure (← instantiateMVars hreal, some hscalar.mvarId!)
  let proof ← mkAppM ``LLexpr.eval_eq_of_vanishes_real
    #[tuple, transferLhsE, rhsE, hreal]
  let proofType ← inferType proof
  let transferName := `llarith_transfer
  let (_, goal) ← (← (← getMainGoal).assert transferName proofType proof).intro1P
  setGoals [goal]
  let hIdent := mkIdent transferName
  if !hasSigns then
    if asLe then
      evalTactic (← `(tactic|
        first
          | simpa [LLexpr.eval_zero, LLexpr.eval_var, LLexpr.eval_add, LLexpr.eval_smul,
              LLexpr.eval_sup, LLexpr.eval_inf, posPart_def, negPart_def, abs, sub_eq_add_neg,
              neg_one_smul, add_assoc, add_comm, add_left_comm] using $hIdent:ident
          | (simp at $hIdent:ident ⊢;
             simp_all [LLexpr.eval_zero, LLexpr.eval_var, LLexpr.eval_add, LLexpr.eval_smul,
               LLexpr.eval_sup, LLexpr.eval_inf, posPart_def, negPart_def, abs, sub_eq_add_neg,
               neg_one_smul, add_assoc, add_comm, add_left_comm];
             all_goals first
               | exact $hIdent:ident
               | simpa [add_assoc, add_comm, add_left_comm] using $hIdent:ident)))
    else
      evalTactic (← `(tactic|
        first
          | simpa [LLexpr.eval_zero, LLexpr.eval_var, LLexpr.eval_add, LLexpr.eval_smul,
              LLexpr.eval_sup, LLexpr.eval_inf, posPart_def, negPart_def, abs, sub_eq_add_neg,
              neg_one_smul, add_assoc, add_comm, add_left_comm] using $hIdent:ident
          | (simp at $hIdent:ident ⊢;
             simp_all [LLexpr.eval_zero, LLexpr.eval_var, LLexpr.eval_add, LLexpr.eval_smul,
               LLexpr.eval_sup, LLexpr.eval_inf, posPart_def, negPart_def, abs, sub_eq_add_neg,
               neg_one_smul, add_assoc, add_comm, add_left_comm];
             all_goals first
               | exact $hIdent:ident
               | convert $hIdent:ident using 1 <;> abel_nf)))
  else if asLe then
    evalTactic (← `(tactic|
      simp at $hIdent:ident ⊢;
      simp_all [LLexpr.eval_zero, LLexpr.eval_var, LLexpr.eval_add, LLexpr.eval_smul,
        LLexpr.eval_sup, LLexpr.eval_inf, posPart_def, negPart_def, abs, sub_eq_add_neg,
        neg_one_smul, add_assoc, add_comm, add_left_comm];
      all_goals first
        | exact $hIdent:ident
        | simpa [add_assoc, add_comm, add_left_comm] using $hIdent:ident))
  else
    evalTactic (← `(tactic|
      simp at $hIdent:ident ⊢;
      simp_all [LLexpr.eval_zero, LLexpr.eval_var, LLexpr.eval_add, LLexpr.eval_smul,
        LLexpr.eval_sup, LLexpr.eval_inf, posPart_def, negPart_def, abs, sub_eq_add_neg,
        neg_one_smul, add_assoc, add_comm, add_left_comm];
      all_goals first
        | exact $hIdent:ident
        | convert $hIdent:ident using 1 <;> abel_nf))
  if let some scalarGoal := scalarGoal then
    setGoals [scalarGoal]

/-- Implementation shared by `llarith` and `llarith_reduce`. -/
def evalLlarith (auto : Bool) : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let targetWhnf ← whnf target
  if let some (_, lhs, rhs) := targetWhnf.eq? <|> target.eq? then
    let type ← inferType lhs
    unless ← withReducible (isDefEq type (← inferType rhs)) do
      throwError "llarith only supports homogeneous equality goals"
    let ((lhsQ, rhsQ), state) ←
      (do
      let lhsQ ← quoteExpr type lhs
      let rhsQ ← quoteExpr type rhs
      return (lhsQ, rhsQ)).run {}
    let signInfos ← collectAtomSigns type state.atoms
    assertAtomSignFacts signInfos
    let signs := AtomSignInfo.toSigns signInfos
    let hasSigns := signInfos.any Option.isSome
    closeByTransfer type (← (lhsQ.applySigns signs).simplify)
      (← (rhsQ.applySigns signs).simplify) state.atoms false hasSigns auto
  else if let some (type, lhs, rhs) := targetWhnf.le? <|> target.le? then
    unless ← withReducible (isDefEq type (← inferType lhs)) do
      throwError "llarith internal error: malformed inequality goal"
    unless ← withReducible (isDefEq type (← inferType rhs)) do
      throwError "llarith only supports homogeneous inequality goals"
    let ((lhsQ, rhsQ), state) ←
      (do
      let lhsQ ← quoteExpr type lhs
      let rhsQ ← quoteExpr type rhs
      return (lhsQ, rhsQ)).run {}
    let signInfos ← collectAtomSigns type state.atoms
    assertAtomSignFacts signInfos
    let signs := AtomSignInfo.toSigns signInfos
    let hasSigns := signInfos.any Option.isSome
    closeByTransfer type (← (lhsQ.applySigns signs).simplify)
      (← (rhsQ.applySigns signs).simplify) state.atoms true hasSigns auto
  else
    throwUnsupportedTarget

/-- Prove lattice-linear identities by checking the corresponding identity over `ℝ`.

The tactic supports equality and non-strict inequality goals built from vector-valued atoms,
`0`, `+`, `-`, unary negation, real scalar multiplication, `⊔`, `⊓`, positive and negative
parts, and absolute values. It also uses atom-level sign hypotheses of the form `0 ≤ x`,
`x ≤ 0`, `0 < x`, or `x < 0`. -/
elab "llarith" : tactic => evalLlarith true

/-- Introduce quantified real scalars with optional user names and fresh `r₀`, `r₁`, … defaults.
Report excess names using the supplied tactic name. -/
def introRealScalars (tacticName : String) (names : Array (TSyntax `ident)) :
    TacticM Unit := do
  let mut goal ← getMainGoal
  let arity := (← goal.getType).getForallArity
  if names.size > arity then
    throwError "{tacticName} expected at most {arity} scalar names, but received {names.size}"
  for i in [:arity] do
    let name ← if h : i < names.size then
      pure names[i].getId
    else
      goal.withContext do
        pure ((← getLCtx).getUnusedName (Name.mkSimple s!"r{i.toSubscriptString}"))
    let (fvar, nextGoal) ← goal.intro name
    goal := nextGoal
    if h : i < names.size then
      goal.withContext <| Term.addLocalVarInfo names[i] (mkFVar fvar)
  replaceMainGoal [goal]

/-- Reduce to a real goal and introduce scalars named `r₀`, `r₁`, … by default.
`llarith_reduce a b` names the first scalars; remaining names are generated freshly.
Supplying more names than atoms is an error. -/
elab "llarith_reduce" names:(ppSpace colGt ident)* : tactic => do
  evalLlarith false
  introRealScalars "llarith_reduce" names

end Tactic

end LLexpr

section Tests

/-- I include these just because I'm (really) happy on how the display
goal window looks with them. TO DO: delete them! -/

private lemma real_abs_abs_add_sub_abs_sub (a b : ℝ) :
    |(|a + b| - |a - b|)| = 2 * min |a| |b| := by
  simp only [abs, max_def, min_def]
  split_ifs <;> linarith

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [VectorLattice E]

example (u v : E) :
    |(|u + v| - |u - v|)| = (2 : ℝ) • (|u| ⊓ |v|) := by
  llarith_reduce
  exact real_abs_abs_add_sub_abs_sub _ _

example (u v : E) : |u + v| ≤ |u| + |v| := by
  llarith_reduce a b
  exact abs_add_le a b

example (u v w : E) : u + (v ⊓ w) = (u + v) ⊓ (u + w) := by
  llarith_reduce a b c
  simp [min_def]
  split_ifs <;> linarith

example (u v w : E) : |u + v + w| ≤ |u| + |v| + |w| := by
  llarith_reduce
  have h₁ := abs_add_le r₀ r₁
  have h₂ := abs_add_le (r₀ + r₁) r₂
  exact h₂.trans (add_le_add_left h₁ _)

example (u v w z : E) :
    u + ((v ⊓ w) ⊔ z) = ((u + v) ⊓ (u + w)) ⊔ (u + z) := by
  llarith_reduce
  simp [min_def, max_def]
  split_ifs <;> linarith

end Tests
