/-
Authors: Pedro Tradacete
-/

import BanLat.PConvexity.Basic
import BanLat.QConcavity.Basic

/-!
# Upper and lower estimates for disjoint vectors

Upper p-estimates bound the norm of a disjoint sum by the scalar p-norm of the individual
norms. Lower q-estimates give the reverse bound. Convexity and concavity imply the
corresponding disjoint estimates with the same constant.
-/

open scoped ENNReal

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- `X` satisfies an upper p-estimate with constant `C ≥ 0` if for every finite family of disjoint
vectors `(x_i)⊆ X`, the inequality `∥∑_i x_i∥ ≤ C (∑_i ∥x_i∥^p)^{1/p}` holds. -/
def UpperEstimateWith (C : ℝ) (X : Type*) [NormedAddCommGroup X] [Lattice X] : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → X), (Pairwise fun i j ↦ IsVLDisjoint (x i) (x j)) →
    ‖∑ i, x i‖ ≤ C * ‖WithLp.toLp p (fun i ↦ ‖x i‖)‖

/-- `X` satisfies a lower q-estimate with constant `C ≥ 0` if for every finite family of disjoint
vectors `(x_i)⊆ X`, the inequality `(∑_i ∥x_i∥^q)^{1/q} ≤ C ∥∑_i x_i∥` holds. -/
def LowerEstimateWith (C : ℝ) (X : Type*) [NormedAddCommGroup X] [Lattice X] : Prop :=
  0 ≤ C ∧ ∀ (n : ℕ) (x : Fin n → X), (Pairwise fun i j ↦ IsVLDisjoint (x i) (x j)) →
    ‖WithLp.toLp q (fun i ↦ ‖x i‖)‖ ≤ C * ‖∑ i, x i‖

/-- A normed lattice satisfies an upper p-estimate when `∥∑_i x_i∥ ≤ C (∑_i ∥x_i∥^p)^{1/p}` holds
for some `C ≥ 0` and all finite pairwise disjoint families. -/
def HasUpperEstimate (X : Type*) [NormedAddCommGroup X] [Lattice X] : Prop :=
  ∃ C, UpperEstimateWith p C X

/-- A normed lattice satisfies a lower q-estimate when `(∑_i ∥x_i∥^q)^{1/q} ≤ C ∥∑_i x_i∥` holds
for some `C ≥ 0` and all finite pairwise disjoint families. -/
def HasLowerEstimate (X : Type*) [NormedAddCommGroup X] [Lattice X] : Prop :=
  ∃ C, LowerEstimateWith q C X

variable {p q} {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]

/-- A p-convex Banach lattice satisfies an upper p-estimate with the same constant. -/
theorem IsPConvexWith.upperEstimateWith {C : ℝ} (hX : IsPConvexWith p C X) :
    UpperEstimateWith p C X := by
  refine ⟨hX.1, fun n x hd ↦ ?_⟩
  simpa only [ContinuousLinearMap.id_apply,
    latticePSum_eq_abs_sum_of_pairwise_isVLDisjoint p x hd, norm_abs_eq_norm] using hX.2 n x

/-- A q-concave Banach lattice satisfies a lower q-estimate with the same constant. -/
theorem IsQConcaveWith.lowerEstimateWith {C : ℝ} (hX : IsQConcaveWith q C X) :
    LowerEstimateWith q C X := by
  refine ⟨hX.1, fun n x hd ↦ ?_⟩
  simpa only [ContinuousLinearMap.id_apply,
    latticePSum_eq_abs_sum_of_pairwise_isVLDisjoint q x hd, norm_abs_eq_norm] using hX.2 n x

/-- Every p-convex Banach lattice satisfies an upper p-estimate. -/
theorem IsPConvex.hasUpperEstimate (hX : IsPConvex p X) : HasUpperEstimate p X :=
  hX.elim fun C hC ↦ ⟨C, IsPConvexWith.upperEstimateWith hC⟩

/-- Every q-concave Banach lattice satisfies a lower q-estimate. -/
theorem IsQConcave.hasLowerEstimate (hX : IsQConcave q X) : HasLowerEstimate q X :=
  hX.elim fun C hC ↦ ⟨C, IsQConcaveWith.lowerEstimateWith hC⟩
