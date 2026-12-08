/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.Examples.Lp.DisjointTests
import BanLat.Preliminaries.ComplementedEmbedding
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Complemented copies of `ℓ¹` in real `L¹`

Let `μ` be a finite measure and let `F` be a norm-bounded subset of real
`L¹(μ)` that is not equi-integrable. The theorem
`MeasureTheory.Lp.exists_complemented_l1_sequence_of_not_unifIntegrable`
shows that `F` contains a sequence equivalent to the canonical basis
of real `ℓ¹` whose norm-closed linear span is complemented in `L¹(μ)`.
-/

open MeasureTheory
open scoped ENNReal lp

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Let `s` be a finite set of natural numbers. Then the sum of
`(1 / 2) ^ (n + 2)` over all `n ∈ s` is at most `1 / 2`. -/
private lemma sum_dyadic_weights_le (s : Finset ℕ) :
    ∑ n ∈ s, (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 2 := by
  have hsum : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) (1 / 2) := by
    convert (hasSum_geometric_of_norm_lt_one
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right ((1 / 2 : ℝ) ^ 2) using 1 <;>
      norm_num [pow_add]
  exact sum_le_hasSum s (fun n _ ↦ pow_nonneg (by norm_num) _) hsum

/-- Let `x ∈ ℓ¹(ℕ, ℝ)`, let `n ∈ ℕ`, and let `c ≥ 0`. If
`|xⱼ| ≤ c * (1 / 2) ^ (j + 2)` for every `j ≠ n`, then replacing the
`n`-th coordinate of `x` by zero gives a vector with `ℓ¹` norm at most
`c / 2`. -/
private lemma norm_sub_diagonal_single_le (y : ℓ¹(ℕ, ℝ)) (n : ℕ) {c : ℝ}
    (hc : 0 ≤ c)
    (hoff : ∀ j : ℕ, j ≠ n → ‖y j‖ ≤ c * (1 / 2 : ℝ) ^ (j + 2)) :
    ‖y - y n • (lp.single 1 n (1 : ℝ) : ℓ¹(ℕ, ℝ))‖ ≤ c * (1 / 2) := by
  have hcoord (j : ℕ) :
      ‖(y - y n • (lp.single 1 n (1 : ℝ) : ℓ¹(ℕ, ℝ))) j‖ ≤
        c * (1 / 2 : ℝ) ^ (j + 2) := by
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply]
    by_cases hjn : j = n
    · subst j
      simp only [lp.single_apply_self, smul_eq_mul, mul_one, sub_self, _root_.norm_zero]
      exact mul_nonneg hc (pow_nonneg (by norm_num) _)
    · simpa only [lp.single_apply_ne _ _ _ hjn, smul_zero, sub_zero] using hoff j hjn
  apply lp.norm_le_of_forall_sum_le (by norm_num) (mul_nonneg hc (by norm_num))
  intro s
  simp only [ENNReal.toReal_one, Real.rpow_one]
  calc
    _ ≤ ∑ j ∈ s, c * (1 / 2 : ℝ) ^ (j + 2) := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = c * ∑ j ∈ s, (1 / 2 : ℝ) ^ (j + 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ c * (1 / 2) := mul_le_mul_of_nonneg_left (sum_dyadic_weights_le s) hc

/-- Let `μ` be a finite measure and let `F` be a norm-bounded subset of real
`L¹(μ)` that is not equi-integrable. Then there is a sequence `(fₙ)` in `F`
with norm-closed linear span `M` and a Banach space isomorphism
`U : ℓ¹(ℕ, ℝ) → M` that sends the `n`-th canonical unit vector to `fₙ` for
every `n`. Moreover, `M` is the range of a bounded linear projection on
`L¹(μ)`. -/
theorem exists_complemented_l1_sequence_of_not_unifIntegrable [IsFiniteMeasure μ]
    {F : Set (Lp ℝ 1 μ)} (hbounded : Bornology.IsBounded F)
    (hF : ¬ UnifIntegrable (fun f : F ↦ ⇑f.1) 1 μ) :
    ∃ f : ℕ → Lp ℝ 1 μ, (∀ n, f n ∈ F) ∧
      ∃ e : ℓ¹(ℕ, ℝ) ≃L[ℝ] (Submodule.span ℝ (Set.range f)).topologicalClosure,
        (∀ n : ℕ, (e (lp.single 1 n (1 : ℝ)) : Lp ℝ 1 μ) = f n) ∧
        (Submodule.span ℝ (Set.range f)).topologicalClosure.ClosedComplemented := by
  obtain ⟨c, hc, f, s, hmem, hs, hd, hlower, hoff⟩ :=
    exists_disjoint_integral_bounds_of_not_unifIntegrable hbounded hF
  obtain ⟨T, hdiag, hcoord⟩ := exists_signed_restriction_map f hs hd
  refine ⟨f, hmem, ?_⟩
  refine ContinuousLinearMap.exists_equiv_span_closure_of_norm_diagonal_error_le
    f (hbounded.subset (Set.range_subset_iff.mpr hmem)) T
    (diagonal := fun n ↦ (T (f n)) n) hc ?_ (δ := 1 / 2) (by norm_num) (by norm_num) ?_
  · intro n
    rw [hdiag n, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hlower n
  · intro n
    exact norm_sub_diagonal_single_le (T (f n)) n hc.le
      (fun j hjn ↦ (hcoord (f n) j).trans (hoff n j hjn.symm))

end MeasureTheory.Lp
