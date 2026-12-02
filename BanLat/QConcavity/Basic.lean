/-
Authors: Pedro Tradacete
-/

import BanLat.LatticePSum.Basic

/-!
# q-concave operators and Banach lattices

For `1 ≤ q ≤ ∞`, a bounded linear operator from a Banach lattice is q-concave when
the $\ell_q$ norms of the norms of its images are bounded by a fixed multiple of the
norms of the corresponding finite lattice q-sums of the inputs.
Admissible constants are nonnegative, and their infimum is attained for q-concave
operators. A Banach lattice is q-concave when its identity operator is q-concave.
The predicate `IsQConcaveWith q C X` records a specified constant, and `qConcavityConstant q X`
is the optimal constant when `X` is q-concave.
Closed vector sublattices inherit lattice q-concavity. Every bounded linear operator
from a Banach lattice is ∞-concave, with optimal constant equal to its operator norm.
-/

open scoped ENNReal Topology

noncomputable section

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]
variable {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded linear operator satisfies the q-concavity estimate with constant `C ≥ 0`
when the $\ell_q$ sums of the norms of its images are at most `C` times the norms of
finite lattice q-sums of the inputs. -/
def ConcaveWith (C : ℝ) (T : X →L[ℝ] E) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → X),
    ‖WithLp.toLp q (fun i ↦ ‖T (x i)‖)‖ ≤ C * ‖latticePSum q x‖

/-- A bounded linear operator from a Banach lattice is q-concave if it satisfies
a q-concavity estimate with some nonnegative constant. -/
def IsQConcaveOp (T : X →L[ℝ] E) : Prop :=
  ∃ C, ConcaveWith q C T

/-- q-concavity constant of an operator.
The infimum of the admissible q-concavity constants of an operator.
It is admissible whenever `IsQConcaveOp q T` holds. -/
def concavityConstant (T : X →L[ℝ] E) : ℝ :=
  sInf {C | ConcaveWith q C T}

/-- A Banach lattice is q-concave when its identity operator is q-concave. -/
def IsQConcave (X : Type*) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [BanachLattice X] : Prop :=
  IsQConcaveOp q (ContinuousLinearMap.id ℝ X)

/-- A Banach lattice is q-concave with constant `C ≥ 0` when the $\ell_q$ norm of the
individual norms is at most `C` times the norm of each finite lattice q-sum. -/
abbrev IsQConcaveWith (C : ℝ) (X : Type*) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [BanachLattice X] : Prop :=
  ConcaveWith q C (ContinuousLinearMap.id ℝ X)

/-- The q-concavity constant of a Banach lattice, defined as that of its identity operator.
When `IsQConcave q X` holds, this is the least `C` satisfying `IsQConcaveWith q C X`. -/
abbrev qConcavityConstant (X : Type*) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [BanachLattice X] : ℝ :=
  concavityConstant q (ContinuousLinearMap.id ℝ X)

/-- A Banach lattice is q-concave iff the $\ell_q$ norm of the individual norms of every finite
family is bounded by a fixed nonnegative constant times the norm of its lattice q-sum. -/
theorem isQConcave_iff :
    IsQConcave q X ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → X),
      ‖WithLp.toLp q (fun i ↦ ‖x i‖)‖ ≤ C * ‖latticePSum q x‖ :=
  Iff.rfl

variable {q} {T : X →L[ℝ] E}

/-- Increasing an admissible constant preserves the operator q-concavity estimate. -/
theorem ConcaveWith.mono {C D : ℝ} (hC : ConcaveWith q C T) (hCD : C ≤ D) :
    ConcaveWith q D T :=
  ⟨hC.1.trans hCD, fun n x ↦ (hC.2 n x).trans
    (mul_le_mul_of_nonneg_right hCD (norm_nonneg _))⟩

/-- Every admissible q-concavity constant bounds the operator norm. -/
theorem ConcaveWith.norm_le {C : ℝ} (hC : ConcaveWith q C T) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC.1 fun x ↦ ?_
  have h := hC.2 1 (fun _ ↦ x)
  rw [latticePSum_fin_one, norm_abs_eq_norm] at h
  simpa only [PiLp.toLp_apply, norm_norm] using
    (PiLp.norm_apply_le (WithLp.toLp q (fun _ : Fin 1 ↦ ‖T x‖)) 0).trans h

private lemma bddBelow_concaveWith :
    BddBelow {C | ConcaveWith q C T} :=
  ⟨0, fun _ hC ↦ hC.1⟩

/-- The optimal operator q-concavity constant is at most every admissible constant. -/
theorem ConcaveWith.concavityConstant_le {C : ℝ} (hC : ConcaveWith q C T) :
    concavityConstant q T ≤ C :=
  csInf_le bddBelow_concaveWith hC

/-- The optimal constant of a q-concave operator is nonnegative. -/
theorem IsQConcaveOp.concavityConstant_nonneg (hT : IsQConcaveOp q T) :
    0 ≤ concavityConstant q T :=
  le_csInf hT (fun _ hC ↦ hC.1)

/-- The set of admissible q-concavity constants of an operator is closed. -/
private lemma isClosed_concaveWith :
    IsClosed {C | ConcaveWith q C T} := by
  simp only [ConcaveWith, Set.ofPred_and, Set.ofPred_forall]
  exact isClosed_Ici.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_id.mul continuous_const))

/-- A q-concave operator satisfies its estimate with the optimal constant. -/
theorem IsQConcaveOp.concavityConstant_spec (hT : IsQConcaveOp q T) :
    ConcaveWith q (concavityConstant q T) T :=
  isClosed_concaveWith.csInf_mem hT bddBelow_concaveWith

/-- The optimal q-concavity constant bounds the operator norm. -/
theorem IsQConcaveOp.norm_le_concavityConstant (hT : IsQConcaveOp q T) :
    ‖T‖ ≤ concavityConstant q T :=
  hT.concavityConstant_spec.norm_le

/-- Admissible constants of a q-concave operator are exactly those greater than
or equal to its optimal constant. -/
theorem IsQConcaveOp.concaveWith_iff (hT : IsQConcaveOp q T) {C : ℝ} :
    ConcaveWith q C T ↔ concavityConstant q T ≤ C :=
  ⟨ConcaveWith.concavityConstant_le, hT.concavityConstant_spec.mono⟩

/-- The zero operator satisfies every q-concavity estimate with constant zero. -/
theorem concaveWith_zero :
    ConcaveWith q 0 (0 : X →L[ℝ] E) := by
  simp [ConcaveWith, Pi.zero_def]

/-- The zero operator is q-concave for every exponent. -/
@[simp]
theorem isQConcaveOp_zero : IsQConcaveOp q (0 : X →L[ℝ] E) :=
  ⟨0, concaveWith_zero⟩

/-- The optimal q-concavity constant of the zero operator is zero. -/
@[simp]
theorem concavityConstant_zero : concavityConstant q (0 : X →L[ℝ] E) = 0 :=
  le_antisymm concaveWith_zero.concavityConstant_le
    isQConcaveOp_zero.concavityConstant_nonneg

/-- Every bounded linear operator from a Banach lattice is ∞-concave
with its operator norm as an admissible constant. -/
theorem concaveWith_top (T : X →L[ℝ] E) : ConcaveWith ∞ ‖T‖ T := by
  refine ⟨norm_nonneg _, fun n x ↦ ?_⟩
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro i
  simpa only [norm_norm] using (T.le_opNorm (x i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_norm_of_abs_le_abs
      ((abs_le_latticePSum ∞ x i).trans (le_abs_self _))) (norm_nonneg T))

/-- Every bounded linear operator from a Banach lattice into a real normed space
is ∞-concave. Completeness of the codomain is not required. -/
theorem isQConcaveOp_top (T : X →L[ℝ] E) : IsQConcaveOp ∞ T :=
  ⟨‖T‖, concaveWith_top T⟩

/-- At exponent infinity, the optimal concavity constant of an operator
is exactly its operator norm. -/
@[simp]
theorem concavityConstant_top (T : X →L[ℝ] E) : concavityConstant ∞ T = ‖T‖ :=
  le_antisymm (concaveWith_top T).concavityConstant_le
    (isQConcaveOp_top T).norm_le_concavityConstant

/-- Every Banach lattice is ∞-concave with constant one. -/
theorem concaveWith_top_id : IsQConcaveWith ∞ 1 X :=
  (concaveWith_top _).mono ContinuousLinearMap.norm_id_le

/-- Every Banach lattice is ∞-concave.
The identity operator admits the constant one. -/
theorem isQConcave_top : IsQConcave ∞ X :=
  ⟨1, concaveWith_top_id⟩

/-- The optimal q-concavity constant of a nontrivial q-concave Banach lattice
is at least one. -/
theorem IsQConcave.one_le_concavityConstant [Nontrivial X] (hX : IsQConcave q X) :
    1 ≤ qConcavityConstant q X := by
  simpa only [ContinuousLinearMap.norm_id] using
    IsQConcaveOp.norm_le_concavityConstant hX

/-- An isometric vector lattice embedding pulls back every q-concavity constant
of its codomain to its domain. -/
theorem ConcaveWith.of_isometry {Y : Type*} [NormedAddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [BanachLattice Y] {C : ℝ} (hC : IsQConcaveWith q C Y)
    (S : VecLatHom X Y) (hS : Isometry S) : IsQConcaveWith q C X := by
  refine ⟨hC.1, fun n x ↦ ?_⟩
  simpa only [ContinuousLinearMap.id_apply, ← latticePSum_map,
    hS.norm_map_of_map_zero (map_zero S)] using hC.2 n (fun i ↦ S (x i))

/-- A Banach lattice admitting an isometric vector lattice embedding into a q-concave
Banach lattice is itself q-concave. -/
theorem IsQConcave.of_isometry {Y : Type*} [NormedAddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [BanachLattice Y] (hY : IsQConcave q Y)
    (S : VecLatHom X Y) (hS : Isometry S) : IsQConcave q X :=
  hY.elim fun C hC ↦ ⟨C, hC.of_isometry S hS⟩

/-- A closed vector sublattice inherits every q-concavity constant
of the ambient Banach lattice. -/
theorem ConcaveWith.id_sublattice {C : ℝ}
    (hC : IsQConcaveWith q C X)
    (Y : VectorSublattice X) (hY : IsClosed (Y : Set X)) :
    letI := Y.banachLatticeCoe hY
    IsQConcaveWith q C Y :=
  letI := Y.banachLatticeCoe hY
  hC.of_isometry Y.subtype isometry_subtype_coe

/-- Every closed vector sublattice of a q-concave Banach lattice is q-concave.
It carries the norm and lattice operations induced by the ambient space. -/
theorem IsQConcave.sublattice (hX : IsQConcave q X)
    (Y : VectorSublattice X) (hY : IsClosed (Y : Set X)) :
    letI := Y.banachLatticeCoe hY
    IsQConcave q Y :=
  letI := Y.banachLatticeCoe hY
  hX.elim fun C hC ↦ ⟨C, hC.id_sublattice Y hY⟩
