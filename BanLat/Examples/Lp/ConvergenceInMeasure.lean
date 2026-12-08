/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.Examples.Lp.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Convergence in measure and lattice truncations in real `L¹`

Let `μ` be a finite measure and let `u` be a nonnegative element of real
`L¹(μ)`. The theorem `MeasureTheory.Lp.tendsto_abs_inf_of_tendstoInMeasure`
shows that if a family `(fᵢ)` in `L¹(μ)` converges to zero in measure, then
the family `(|fᵢ| ⊓ u)` converges to zero in the `L¹` norm.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If `f n` converges to zero in measure and `|g n| ≤ |f n|` in real `L¹(μ)`,
then `g n` also converges to zero in measure. -/
theorem tendstoInMeasure_zero_of_abs_le {f g : ℕ → Lp ℝ 1 μ}
    (hlim : TendstoInMeasure μ (fun n ↦ ⇑(f n)) atTop 0)
    (hle : ∀ n, |g n| ≤ |f n|) :
    TendstoInMeasure μ (fun n ↦ ⇑(g n)) atTop 0 := by
  rw [tendstoInMeasure_iff_norm] at hlim ⊢
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hlim ⊢
  intro ε hε
  refine tendsto_nhds_bot_mono (hlim ε hε) (Eventually.of_forall fun n ↦ ?_)
  apply measure_mono_ae
  filter_upwards [(coeFn_le _ _).mpr (hle n), coeFn_abs (g n), coeFn_abs (f n)]
    with a ha hg hf
  change ε ≤ |g n a| → ε ≤ |f n a|
  rw [hg, hf] at ha
  exact fun hεg ↦ hεg.trans ha

/-- For a finite measure `μ`, if `f n ∈ L¹(μ)` converges to zero in measure,
then `|f n| ⊓ u` converges to zero in `L¹(μ)` for every `u ≥ 0` in `L¹(μ)`. -/
theorem tendsto_abs_inf_of_tendstoInMeasure [IsFiniteMeasure μ] {f : ℕ → Lp ℝ 1 μ}
    (hlim : TendstoInMeasure μ (fun n ↦ ⇑(f n)) atTop 0)
    {u : Lp ℝ 1 μ} (hu : 0 ≤ u) :
    Tendsto (fun n ↦ |f n| ⊓ u) atTop (𝓝 0) := by
  let v : ℕ → Lp ℝ 1 μ := fun n ↦ |f n| ⊓ u
  have hv (n) : 0 ≤ v n := le_inf (abs_nonneg _) hu
  have hui : UnifIntegrable (fun n ↦ ⇑(v n)) 1 μ := by
    refine (unifIntegrable_const (ι := ℕ) le_rfl (by norm_num) (Lp.memLp u)).ae_mono
      (fun n ↦ Lp.aestronglyMeasurable (v n)) fun n ↦ ?_
    filter_upwards [(coeFn_nonneg (v n)).mpr (hv n), (coeFn_nonneg u).mpr hu,
      (coeFn_le (v n) u).mpr inf_le_right] with a ha hb hab
    rw [Real.enorm_eq_ofReal ha, Real.enorm_eq_ofReal hb]
    exact ENNReal.ofReal_le_ofReal hab
  have hmeasure : TendstoInMeasure μ (fun n ↦ ⇑(v n)) atTop 0 :=
    tendstoInMeasure_zero_of_abs_le hlim fun n ↦ by
      rw [abs_of_nonneg (hv n)]
      exact inf_le_left
  have hnorm := tendsto_Lp_finite_of_tendstoInMeasure le_rfl (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
    (fun n ↦ Lp.aestronglyMeasurable (v n)) MemLp.zero hui hmeasure
  simpa only [MemLp.toLp_zero] using
    (tendsto_Lp_iff_tendsto_eLpNorm v (0 : α → ℝ) MemLp.zero).mpr hnorm

end MeasureTheory.Lp
