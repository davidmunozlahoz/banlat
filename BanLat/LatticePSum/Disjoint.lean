/-
Authors: Pedro Tradacete
-/

import BanLat.LatticePSum.Basic

/-!
# Lattice power sums of disjoint families

For a finite pairwise disjoint family, every lattice p-sum equals the absolute value
of the ordinary sum. This identifies convexity and concavity inequalities on disjoint families
with upper and lower estimates.
-/

open scoped ENNReal

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
variable {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]

/-- A lattice p-sum of pairwise disjoint vectors equals the absolute value of their sum,
including the exponent infinity. -/
theorem latticePSum_eq_abs_sum_of_pairwise_isVLDisjoint {n : ℕ} (x : Fin n → X)
    (hd : Pairwise fun i j ↦ IsVLDisjoint (x i) (x j)) :
    latticePSum p x = |∑ i, x i| := by
  have habs : |∑ i, x i| = ∑ i, |x i| := by
    simpa only [one_smul, abs_one] using
      abs_sum_of_pairwise_isVLDisjoint (α := fun _ ↦ (1 : ℝ)) hd
  refine le_antisymm ((latticePSum_le_sum_abs p x).trans_eq habs.symm) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Fin.sum_univ_zero, abs_zero, latticePSum_fin_zero, le_refl]
  have hdabs : Pairwise fun i j ↦ IsVLDisjoint |x i| |x j| :=
    fun _ _ hij ↦ by simpa only [IsVLDisjoint, abs_abs] using hd hij
  rw [habs, sum_eq_sup_of_pairwise_isVLDisjoint_of_nonneg hn (fun i ↦ abs_nonneg (x i)) hdabs]
  exact Finset.sup'_le _ _ (fun i _ ↦ abs_le_latticePSum p x i)
