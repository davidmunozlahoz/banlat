/-
Authors: Pedro Tradacete
-/

import BanLat.Examples.CofK.Basic
import BanLat.Operators.IdealCenter

/-!
# The ideal center of continuous functions

On a compact space, central operators on the vector lattice of real-valued continuous
functions are precisely multiplication by continuous functions. The multiplier is the
image of the constant function `1` by the operator, and positivity corresponds to a nonnegative
multiplier. Every central idempotent is a band projection.
-/

namespace ContinuousMap

variable {K : Type*} [TopologicalSpace K]

private lemma apply_eq_zero_of_abs_le {T : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)} {c : ℝ}
    (hT : ∀ f, |T f| ≤ c • |f|) {f : C(K, ℝ)} {t : K} (hf : f t = 0) :
    T f t = 0 := by
  have h := ContinuousMap.le_def.mp (hT f) t
  simpa [ContinuousMap.abs_apply, ContinuousMap.smul_apply, hf] using h

/-- Multiplication by a continuous function is a positive operator exactly when the
function is nonnegative. -/
theorem mulLeft_nonneg_iff (f : C(K, ℝ)) : 0 ≤ LinearMap.mulLeft ℝ f ↔ 0 ≤ f := by
  constructor
  · exact fun h ↦ by
      simpa only [LinearMap.mulLeft_apply, mul_one] using
        (Positive.zero_le_iff.mp h) 1 (fun _ ↦ zero_le_one)
  · exact fun hf ↦ Positive.zero_le_iff.mpr fun g hg t ↦ mul_nonneg (hf t) (hg t)

/-- A central operator on the space of continuous functions `C(K, ℝ)` coincides with multiplication
by its value at `1`. -/
theorem eq_mulLeft_of_isCentralOperator {T : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)}
    (hT : IsCentralOperator T) : T = LinearMap.mulLeft ℝ (T 1) := by
  obtain ⟨c, _, hc⟩ := isCentralOperator_iff_exists_abs_le.mp hT
  ext f t
  have h := apply_eq_zero_of_abs_le hc (f := f - f t • 1) (t := t) (by simp)
  simpa [map_sub, map_smul, sub_eq_zero, mul_comm] using h

/-- Multiplication by a continuous function on a compact space is a central operator. -/
theorem isCentralOperator_mulLeft [CompactSpace K] (f : C(K, ℝ)) :
    IsCentralOperator (LinearMap.mulLeft ℝ f) := by
  refine isCentralOperator_iff_exists_abs_le.mpr ⟨‖f‖, norm_nonneg f, fun g t ↦ ?_⟩
  change |f t * g t| ≤ ‖f‖ * |g t|
  simpa only [abs_mul, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_right (norm_coe_le_norm f t) (abs_nonneg (g t))

/-- On a space of continuous functions on a compact space, an operator is central exactly when it
is multiplication by its value at the constant function `1`. -/
theorem isCentralOperator_iff_eq_mulLeft [CompactSpace K]
    (T : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)) :
    IsCentralOperator T ↔ T = LinearMap.mulLeft ℝ (T 1) :=
  ⟨eq_mulLeft_of_isCentralOperator, fun h ↦ h ▸ isCentralOperator_mulLeft (T 1)⟩

private lemma mulLeft_idempotent_values {f : C(K, ℝ)}
    (h : LinearMap.mulLeft ℝ f ∘ₗ LinearMap.mulLeft ℝ f = LinearMap.mulLeft ℝ f)
    (t : K) : f t = 0 ∨ f t = 1 := by
  have ht := congrArg (fun S : C(K, ℝ) →ₗ[ℝ] C(K, ℝ) ↦ S 1 t) h
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one,
    ContinuousMap.mul_apply] at ht
  simpa only [sub_eq_zero] using
    (mul_eq_zero.mp (by nlinarith [ht] : f t * (f t - 1) = 0))

/-- Every central idempotent on continuous functions is a band projection. -/
theorem exists_bandProjection_of_isCentralOperator_of_idempotent
    {T : C(K, ℝ) →ₗ[ℝ] C(K, ℝ)} (hT : IsCentralOperator T) (hidem : T ∘ₗ T = T) :
    ∃ B : ProjectionBand C(K, ℝ), B.bandProjection = T := by
  have hmul := eq_mulLeft_of_isCentralOperator hT
  have hvalues := mulLeft_idempotent_values (hmul ▸ hidem)
  have hbounds (t : K) : 0 ≤ T 1 t ∧ T 1 t ≤ 1 :=
    (hvalues t).elim (fun h ↦ by simp only [h, le_refl, zero_le_one, and_self])
      (fun h ↦ by simp only [h, le_refl, zero_le_one, and_self])
  refine (ProjectionBand.bandProjection_iff T).mpr ⟨hidem, ?_, ?_⟩
  · exact hmul ▸ (mulLeft_nonneg_iff (T 1)).mpr (fun t ↦ (hbounds t).1)
  · exact hmul ▸ Positive.le_iff.mpr (fun g hg t ↦
      mul_le_of_le_one_left (hg t) (hbounds t).2)

end ContinuousMap
