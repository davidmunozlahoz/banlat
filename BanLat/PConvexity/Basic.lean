/-
Authors: Pedro Tradacete
-/

import BanLat.LatticePSum.Basic

/-!
# p-convex operators and Banach lattices

For `1 ≤ p ≤ ∞`, a bounded linear operator into a Banach lattice is p-convex when
finite lattice p-sums of its images are norm bounded by a fixed multiple of the ℓᵖ norms
of the input norms. Admissible constants are nonnegative, and their infimum is attained
for p-convex operators. A Banach lattice is p-convex when its identity operator is p-convex.
The predicate `IsPConvexWith p C X` records a specified constant, and `pConvexityConstant p X`
is the optimal constant when `X` is p-convex. Closed vector sublattices inherit lattice
p-convexity. Every bounded linear operator into a Banach lattice is 1-convex, with optimal
constant equal to its operator norm.
-/

open scoped ENNReal Topology

noncomputable section

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
variable {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded linear operator satisfies the p-convexity estimate with constant `C ≥ 0`
when lattice p-sums of its images are bounded in norm by `C` times the ℓᵖ sums of the
norms of the inputs. -/
def ConvexWith (C : ℝ) (T : E →L[ℝ] X) : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → E),
    ‖latticePSum p (fun i ↦ T (x i))‖ ≤ C * ‖WithLp.toLp p (fun i ↦ ‖x i‖)‖

/-- A bounded linear operator into a Banach lattice is p-convex if it satisfies
a p-convexity estimate with some nonnegative constant. -/
def IsPConvexOp (T : E →L[ℝ] X) : Prop :=
  ∃ C, ConvexWith p C T

/-- p-convexity constant of an operator.
The infimum of the admissible p-convexity constants of an operator.
It is admissible whenever `IsPConvexOp p T` holds. -/
def convexityConstant (T : E →L[ℝ] X) : ℝ :=
  sInf {C | ConvexWith p C T}

/-- A Banach lattice is p-convex when its identity operator is p-convex. -/
def IsPConvex (X : Type*) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [BanachLattice X] : Prop :=
  IsPConvexOp p (ContinuousLinearMap.id ℝ X)

/-- A Banach lattice is p-convex with constant `C ≥ 0` when the norm of each finite lattice
p-sum is at most `C` times the ℓᵖ norm of the individual norms. -/
abbrev IsPConvexWith (C : ℝ) (X : Type*) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [BanachLattice X] : Prop :=
  ConvexWith p C (ContinuousLinearMap.id ℝ X)

/-- The p-convexity constant of a Banach lattice, defined as that of its identity operator.
When `IsPConvex p X` holds, this is the least `C` satisfying `IsPConvexWith p C X`. -/
abbrev pConvexityConstant (X : Type*) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [BanachLattice X] : ℝ :=
  convexityConstant p (ContinuousLinearMap.id ℝ X)

/-- A Banach lattice is p-convex iff the norm of every finite lattice p-sum is bounded
by a fixed nonnegative constant times the ℓᵖ norm of the individual norms. -/
theorem isPConvex_iff :
    IsPConvex p X ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → X),
      ‖latticePSum p x‖ ≤ C * ‖WithLp.toLp p (fun i ↦ ‖x i‖)‖ :=
  Iff.rfl

variable {p} {T : E →L[ℝ] X}

/-- Increasing an admissible constant preserves the operator p-convexity estimate. -/
theorem ConvexWith.mono {C D : ℝ} (hC : ConvexWith p C T) (hCD : C ≤ D) :
    ConvexWith p D T :=
  ⟨hC.1.trans hCD, fun n x ↦ (hC.2 n x).trans
    (mul_le_mul_of_nonneg_right hCD (norm_nonneg _))⟩

/-- Every admissible p-convexity constant bounds the operator norm. -/
theorem ConvexWith.norm_le {C : ℝ} (hC : ConvexWith p C T) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC.1 fun x ↦ ?_
  have h := hC.2 1 (fun _ ↦ x)
  rw [latticePSum_fin_one, norm_abs_eq_norm] at h
  simpa [PiLp.norm_toLp_const', Function.const_def] using h

private lemma bddBelow_convexWith :
    BddBelow {C | ConvexWith p C T} :=
  ⟨0, fun _ hC ↦ hC.1⟩

/-- The optimal operator p-convexity constant is at most every admissible constant. -/
theorem ConvexWith.convexityConstant_le {C : ℝ} (hC : ConvexWith p C T) :
    convexityConstant p T ≤ C :=
  csInf_le bddBelow_convexWith hC

/-- The optimal constant of a p-convex operator is nonnegative. -/
theorem IsPConvexOp.convexityConstant_nonneg (hT : IsPConvexOp p T) :
    0 ≤ convexityConstant p T :=
  le_csInf hT (fun _ hC ↦ hC.1)

private lemma isClosed_convexWith :
    IsClosed {C | ConvexWith p C T} := by
  simp only [ConvexWith, Set.ofPred_and, Set.ofPred_forall]
  exact isClosed_Ici.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_id.mul continuous_const))

/-- A p-convex operator satisfies its estimate with the optimal constant. -/
theorem IsPConvexOp.convexityConstant_spec (hT : IsPConvexOp p T) :
    ConvexWith p (convexityConstant p T) T :=
  isClosed_convexWith.csInf_mem hT bddBelow_convexWith

/-- The optimal p-convexity constant bounds the operator norm. -/
theorem IsPConvexOp.norm_le_convexityConstant (hT : IsPConvexOp p T) :
    ‖T‖ ≤ convexityConstant p T :=
  hT.convexityConstant_spec.norm_le

/-- Admissible constants of a p-convex operator are exactly those greater than
or equal to its optimal constant. -/
theorem IsPConvexOp.convexWith_iff (hT : IsPConvexOp p T) {C : ℝ} :
    ConvexWith p C T ↔ convexityConstant p T ≤ C :=
  ⟨ConvexWith.convexityConstant_le, hT.convexityConstant_spec.mono⟩

/-- The zero operator satisfies every p-convexity estimate with constant zero. -/
theorem convexWith_zero :
    ConvexWith p 0 (0 : E →L[ℝ] X) := by
  simp [ConvexWith, latticePSum_zero]

/-- The zero operator is p-convex for every exponent. -/
@[simp]
theorem isPConvexOp_zero : IsPConvexOp p (0 : E →L[ℝ] X) :=
  ⟨0, convexWith_zero⟩

/-- The optimal p-convexity constant of the zero operator is zero. -/
@[simp]
theorem convexityConstant_zero : convexityConstant p (0 : E →L[ℝ] X) = 0 :=
  le_antisymm convexWith_zero.convexityConstant_le
    isPConvexOp_zero.convexityConstant_nonneg

/-- Every bounded linear operator into a Banach lattice is 1-convex
with its operator norm as an admissible constant. -/
theorem convexWith_one (T : E →L[ℝ] X) : ConvexWith 1 ‖T‖ T := by
  refine ⟨norm_nonneg _, fun n x ↦ ?_⟩
  simp only [latticePSum_one, PiLp.norm_eq_of_L1, norm_norm]
  calc
    ‖∑ i, |T (x i)|‖ ≤ ∑ i, ‖T (x i)‖ := by
      simpa only [norm_abs_eq_norm] using
        norm_sum_le (Finset.univ : Finset (Fin n)) (fun i ↦ |T (x i)|)
    _ ≤ ∑ i, ‖T‖ * ‖x i‖ := Finset.sum_le_sum fun i _ ↦ T.le_opNorm (x i)
    _ = ‖T‖ * ∑ i, ‖x i‖ := (Finset.mul_sum ..).symm

/-- Every bounded linear operator from a real normed space into a Banach lattice
is 1-convex. Completeness of the domain is not required. -/
theorem isPConvexOp_one (T : E →L[ℝ] X) : IsPConvexOp 1 T :=
  ⟨‖T‖, convexWith_one T⟩

/-- At exponent one, the optimal convexity constant of an operator
is exactly its operator norm. -/
@[simp]
theorem convexityConstant_one (T : E →L[ℝ] X) : convexityConstant 1 T = ‖T‖ :=
  le_antisymm (convexWith_one T).convexityConstant_le
    (isPConvexOp_one T).norm_le_convexityConstant

/-- Every Banach lattice is 1-convex with constant one, by the triangle inequality
and the lattice norm identity. -/
theorem convexWith_one_id : IsPConvexWith 1 1 X :=
  (convexWith_one _).mono ContinuousLinearMap.norm_id_le

/-- Every Banach lattice is 1-convex.
The identity operator admits the constant one. -/
theorem isPConvex_one : IsPConvex 1 X :=
  ⟨1, convexWith_one_id⟩

/-- The optimal p-convexity constant of a nontrivial p-convex Banach lattice
is at least one. -/
theorem IsPConvex.one_le_convexityConstant [Nontrivial X] (hX : IsPConvex p X) :
    1 ≤ pConvexityConstant p X := by
  simpa only [ContinuousLinearMap.norm_id] using
    IsPConvexOp.norm_le_convexityConstant hX

/-- An isometric vector lattice embedding pulls back every p-convexity constant
of its codomain to its domain. -/
theorem ConvexWith.of_isometry {Y : Type*} [NormedAddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [BanachLattice Y] {C : ℝ} (hC : IsPConvexWith p C Y)
    (S : VecLatHom X Y) (hS : Isometry S) : IsPConvexWith p C X := by
  refine ⟨hC.1, fun n x ↦ ?_⟩
  simpa only [ContinuousLinearMap.id_apply, ← latticePSum_map,
    hS.norm_map_of_map_zero (map_zero S)] using hC.2 n (fun i ↦ S (x i))

/-- A Banach lattice admitting an isometric vector lattice embedding into a p-convex
Banach lattice is itself p-convex. -/
theorem IsPConvex.of_isometry {Y : Type*} [NormedAddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [BanachLattice Y] (hY : IsPConvex p Y)
    (S : VecLatHom X Y) (hS : Isometry S) : IsPConvex p X :=
  hY.elim fun C hC ↦ ⟨C, hC.of_isometry S hS⟩

/-- A closed vector sublattice inherits every p-convexity constant
of the ambient Banach lattice. -/
theorem ConvexWith.id_sublattice {C : ℝ}
    (hC : IsPConvexWith p C X)
    (Y : VectorSublattice X) (hY : IsClosed (Y : Set X)) :
    letI := Y.banachLatticeCoe hY
    IsPConvexWith p C Y :=
  letI := Y.banachLatticeCoe hY
  hC.of_isometry Y.subtype isometry_subtype_coe

/-- Every closed vector sublattice of a p-convex Banach lattice is p-convex.
It carries the norm and lattice operations induced by the ambient space. -/
theorem IsPConvex.sublattice (hX : IsPConvex p X)
    (Y : VectorSublattice X) (hY : IsClosed (Y : Set X)) :
    letI := Y.banachLatticeCoe hY
    IsPConvex p Y :=
  letI := Y.banachLatticeCoe hY
  hX.elim fun C hC ↦ ⟨C, hC.id_sublattice Y hY⟩
