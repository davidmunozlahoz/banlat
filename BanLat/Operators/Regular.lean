/-
Authors: David Muñoz-Lahoz, Gonzalo Martínez-Fernández
-/

import BanLat.Operators.OrderBounded
import BanLat.OrderComplete

/-!
# Regular operators

An operator between vector lattices is **regular** (`IsRegularOp`) if it can
be written as the difference of two positive operators. Every regular operator
is order bounded. The converse holds when the codomain is order complete.

Between normed vector lattices, a **regular continuous operator** (`RegularContinuousLinearMap`)
is a continuous linear map `T` admitting a continuous positive majorant `S` such that
`|T x| ≤ S |x|` for all `x`. Equivalently, `T` is a difference of two positive continuous linear
maps. The regular norm on this space is defined in `BanLat.Operators.RegularNorm`.
-/

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Lattice X] [Lattice Y] [IsOrderedAddMonoid X]
  [IsOrderedAddMonoid Y] [VectorLattice X] [VectorLattice Y]

/-- A linear map is **regular** if it is the difference of two positive
operators. -/
def IsRegularOp (f : X →ₗ[ℝ] Y) : Prop :=
  ∃ g h : X →ₗ[ℝ] Y, Positive g ∧ Positive h ∧ f = g - h

namespace IsRegularOp

/-- Every regular operator is order bounded. -/
theorem isOrderBounded {f : X →ₗ[ℝ] Y}
    (hf : IsRegularOp f) : IsOrderBounded f := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  exact IsOrderBounded.sub
    (Positive.isOrderBounded hg) (Positive.isOrderBounded hh)

end IsRegularOp

/-! ## Regular continuous operators -/

variable (E F : Type*) [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [NormedVectorLattice E] [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [NormedVectorLattice F]

/-- Continuous operators admitting continuous absolute-value majorants form a submodule. -/
private def regularSubmodule : Submodule ℝ (E →L[ℝ] F) where
  carrier := {T | ∃ S : E →L[ℝ] F, ∀ x, |T x| ≤ S |x|}
  zero_mem' := ⟨0, fun x ↦ by simp⟩
  add_mem' := fun ⟨S, hS⟩ ⟨R, hR⟩ ↦
    ⟨S + R, fun x ↦ (abs_add_le _ _).trans (add_le_add (hS x) (hR x))⟩
  smul_mem' := fun c T ⟨S, hS⟩ ↦ ⟨|c| • S, fun x ↦ by
    simpa only [smul_apply, abs_smul'] using
      smul_le_smul_of_nonneg_left (hS x) (abs_nonneg c)⟩

/-- Continuous linear operators admitting a continuous positive majorant. -/
def RegularContinuousLinearMap : Type _ := ↥(regularSubmodule E F)

namespace RegularContinuousLinearMap

variable {E F}

/-- Regular continuous operators form an additive commutative group. -/
noncomputable instance : AddCommGroup (RegularContinuousLinearMap E F) :=
  inferInstanceAs (AddCommGroup (regularSubmodule E F))

/-- Regular continuous operators form a real vector space. -/
noncomputable instance : Module ℝ (RegularContinuousLinearMap E F) :=
  inferInstanceAs (Module ℝ (regularSubmodule E F))

/-- Forgetting regularity is a linear map to continuous linear operators. -/
def toContinuousLinearMap : RegularContinuousLinearMap E F →ₗ[ℝ] (E →L[ℝ] F) :=
  (regularSubmodule E F).subtype

/-- Forgetting regularity is injective. -/
theorem toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap (E := E) (F := F)) :=
  Subtype.val_injective

/-- Regular continuous operators act on vectors by their underlying continuous linear map. -/
instance : FunLike (RegularContinuousLinearMap E F) E F where
  coe T := toContinuousLinearMap T
  coe_injective _ _ h :=
    toContinuousLinearMap_injective (ContinuousLinearMap.ext (congrFun h))

/-- Regular continuous operators are continuous linear maps. -/
instance : ContinuousLinearMapClass (RegularContinuousLinearMap E F) ℝ E F where
  map_add T := map_add (toContinuousLinearMap T)
  map_smulₛₗ T := (toContinuousLinearMap T).map_smul'
  map_continuous T := (toContinuousLinearMap T).continuous

/-- Equality of regular continuous operators is determined by their values. -/
@[ext]
theorem ext {T S : RegularContinuousLinearMap E F} (h : ∀ x, T x = S x) : T = S :=
  DFunLike.ext T S h

/-- Forgetting regularity preserves evaluation. -/
@[simp]
theorem toContinuousLinearMap_apply (T : RegularContinuousLinearMap E F) (x : E) :
    toContinuousLinearMap T x = T x := rfl

/-- Bundle an operator together with a continuous majorant of its absolute values. -/
def ofDomination (T S : E →L[ℝ] F) (h : ∀ x, |T x| ≤ S |x|) :
    RegularContinuousLinearMap E F :=
  ⟨T, ⟨S, h⟩⟩

/-- Forgetting the domination witness recovers the original operator. -/
@[simp]
theorem toContinuousLinearMap_ofDomination (T S : E →L[ℝ] F)
    (h : ∀ x, |T x| ≤ S |x|) :
    toContinuousLinearMap (ofDomination T S h) = T := rfl

/-- Every regular continuous operator admits a continuous majorant of its absolute values. -/
theorem exists_dominating (T : RegularContinuousLinearMap E F) :
    ∃ S : E →L[ℝ] F, ∀ x, |T x| ≤ S |x| :=
  T.property

/-- A majorant of absolute values is positive. -/
theorem positive_of_domination {T S : E →L[ℝ] F} (h : ∀ x, |T x| ≤ S |x|) :
    Positive S.toLinearMap := by
  intro x hx
  change 0 ≤ S x
  exact (abs_nonneg (T x)).trans (by simpa only [abs_of_nonneg hx] using h x)

/-- Positive continuous linear maps are regular continuous operators. -/
def ofPositive (T : E →L[ℝ] F) (h : Positive T.toLinearMap) :
    RegularContinuousLinearMap E F :=
  ofDomination T T h.abs_le_map_abs

/-- Every regular continuous operator is a difference of positive continuous linear maps. -/
theorem exists_positive_decomposition (T : RegularContinuousLinearMap E F) :
    ∃ A B : E →L[ℝ] F, Positive A.toLinearMap ∧ Positive B.toLinearMap ∧
      toContinuousLinearMap T = A - B := by
  obtain ⟨S, hS⟩ := T.exists_dominating
  exact ⟨S, S - toContinuousLinearMap T, positive_of_domination hS,
    fun x hx ↦ show 0 ≤ S x - T x from sub_nonneg.mpr ((le_abs_self (T x)).trans
      (by simpa only [abs_of_nonneg hx] using hS x)), (sub_sub_cancel S _).symm⟩

/-- The underlying linear map of a regular continuous operator is regular. -/
theorem isRegularOp (T : RegularContinuousLinearMap E F) :
    IsRegularOp (toContinuousLinearMap T).toLinearMap := by
  obtain ⟨A, B, hA, hB, h⟩ := T.exists_positive_decomposition
  exact ⟨A.toLinearMap, B.toLinearMap, hA, hB, congrArg ContinuousLinearMap.toLinearMap h⟩

/-- A difference of positive continuous operators defines a regular continuous operator. -/
def ofDecomposition (A B : E →L[ℝ] F)
    (hA : Positive A.toLinearMap) (hB : Positive B.toLinearMap) :
    RegularContinuousLinearMap E F :=
  ofDomination (A - B) (A + B) (fun x ↦ by
    change |A x - B x| ≤ A |x| + B |x|
    simpa only [sub_eq_add_neg, ContinuousLinearMap.coe_coe] using (abs_add_le (A x) (-B x)).trans
      (add_le_add (hA.abs_le_map_abs x) ((abs_neg (B x)).trans_le (hB.abs_le_map_abs x))))

/-- On a Banach lattice, a regular linear map defines a regular continuous operator. -/
noncomputable def ofRegular [CompleteSpace E] (T : E →L[ℝ] F)
    (h : IsRegularOp T.toLinearMap) : RegularContinuousLinearMap E F := by
  refine ⟨T, ?_⟩
  let : BanachLattice E := {}
  obtain ⟨A, B, hA, hB, hT⟩ := h
  let A' : E →L[ℝ] F := ⟨A, hA.continuous⟩
  let B' : E →L[ℝ] F := ⟨B, hB.continuous⟩
  have heq : T = A' - B' := ContinuousLinearMap.ext (fun x ↦ DFunLike.congr_fun hT x)
  rw [heq]
  exact (ofDecomposition A' B' hA hB).property

variable {G : Type*} [NormedAddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
  [NormedVectorLattice G]

/-- Continuous majorants of absolute values compose. -/
theorem domination_comp (S A : F →L[ℝ] G) (T B : E →L[ℝ] F)
    (hA : ∀ y, |S y| ≤ A |y|) (hB : ∀ x, |T x| ≤ B |x|) :
    ∀ x, |(S.comp T) x| ≤ (A.comp B) |x| :=
  fun x ↦ (hA (T x)).trans
    ((Positive.monotone_iff.mpr (positive_of_domination hA)) (hB x))

/-- Composition of regular continuous operators. -/
def comp (S : RegularContinuousLinearMap F G) (T : RegularContinuousLinearMap E F) :
    RegularContinuousLinearMap E G := by
  refine ⟨(toContinuousLinearMap S).comp (toContinuousLinearMap T), ?_⟩
  obtain ⟨A, hA⟩ := S.exists_dominating
  obtain ⟨B, hB⟩ := T.exists_dominating
  exact ⟨A.comp B, domination_comp _ A _ B hA hB⟩

/-- Forgetting regularity preserves composition. -/
@[simp]
theorem toContinuousLinearMap_comp
    (S : RegularContinuousLinearMap F G) (T : RegularContinuousLinearMap E F) :
    toContinuousLinearMap (S.comp T) =
      (toContinuousLinearMap S).comp (toContinuousLinearMap T) := rfl

/-- Evaluation of a composition of regular continuous operators. -/
@[simp]
theorem comp_apply (S : RegularContinuousLinearMap F G)
    (T : RegularContinuousLinearMap E F) (x : E) : S.comp T x = S (T x) := rfl

/-- Forgetting regularity of a positive operator recovers the original map. -/
@[simp]
theorem toContinuousLinearMap_ofPositive (T : E →L[ℝ] F) (h : Positive T.toLinearMap) :
    toContinuousLinearMap (ofPositive T h) = T := rfl

/-- Forgetting a positive decomposition recovers the difference of its factors. -/
@[simp]
theorem toContinuousLinearMap_ofDecomposition (A B : E →L[ℝ] F)
    (hA : Positive A.toLinearMap) (hB : Positive B.toLinearMap) :
    toContinuousLinearMap (ofDecomposition A B hA hB) = A - B := rfl

/-- Bundling algebraic regularity on a complete domain preserves the underlying map. -/
@[simp]
theorem toContinuousLinearMap_ofRegular [CompleteSpace E] (T : E →L[ℝ] F)
    (h : IsRegularOp T.toLinearMap) :
    toContinuousLinearMap (ofRegular T h) = T := rfl

end RegularContinuousLinearMap
