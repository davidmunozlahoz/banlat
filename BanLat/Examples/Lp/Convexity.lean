/-
Authors: Pedro Tradacete
-/

import BanLat.Examples.Lp.Basic
import BanLat.QConcavity.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Convexity and concavity of Lᵖ spaces

For any measure and `1 ≤ p ≤ ∞`, the norm of a finite lattice p-sum in `Lᵖ(μ)` equals
the ℓᵖ norm of the individual norms. Thus `Lᵖ(μ)` is r-convex for `1 ≤ r ≤ p` and
q-concave for `p ≤ q ≤ ∞`, in both cases with constant one.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {p : ℝ≥0∞} {n : ℕ}

/-- A positively homogeneous continuous function of finitely many Lᵖ functions lies in Lᵖ. -/
private lemma memLp_posHomFunction (x : Fin n → Lp ℝ p μ) (f : posHomFunctions n) :
    MemLp (fun t ↦ f (fun i ↦ x i t)) p μ := by
  have hx : MemLp (fun t i ↦ x i t) p μ := memLp_pi_iff.mpr fun i ↦ Lp.memLp (x i)
  exact hx.of_le_mul (c := ‖f‖) (f.1.continuous.comp_aestronglyMeasurable
    hx.aestronglyMeasurable) (.of_forall fun t ↦
      (PosHomFunction.abs_apply_le_norm_mul_norm f (fun i ↦ x i t)).trans_eq (mul_comm _ _))

variable [Fact (1 ≤ p)]

/-- A lattice q-sum in Lᵖ agrees almost everywhere with the pointwise `ℓ^q` norm. -/
theorem coeFn_latticePSum (q : ℝ≥0∞) [Fact (1 ≤ q)] (x : Fin n → Lp ℝ p μ) :
    ⇑(latticePSum q x) =ᵐ[μ] fun t ↦ ‖WithLp.toLp q (fun i ↦ x i t)‖ := by
  let V : VecLatHom (posHomFunctions n) (Lp ℝ p μ) :=
    { toFun := fun f ↦ (memLp_posHomFunction x f).toLp _
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl }
  have hV : ∀ i, V (PosHomFunction.coordinate i) = x i :=
    fun i ↦ toLp_coeFn (x i) (Lp.memLp (x i))
  rw [latticePSum, ← PosHomFunction.eq_functionalCalculus_of_map_coordinate x V hV]
  exact (memLp_posHomFunction x (pSumFunction q n)).coeFn_toLp

/-- For `1 ≤ p < ∞`, every finite family `(x_i)` in `Lᵖ(μ)` satisfies
`‖(∑_i |x_i|^p)^{1/p}‖ = (∑_i ‖x_i‖^p)^{1/p}`. -/
private lemma norm_latticePSum_coe {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (x : Fin n → Lp ℝ (p : ℝ≥0∞) μ) :
    ‖latticePSum p x‖ = ‖WithLp.toLp p (fun i ↦ ‖x i‖)‖ := by
  have hp : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ (p : ℝ≥0∞))).ne'
  have hpr := ENNReal.toReal_pos hp ENNReal.coe_ne_top
  have hsum (a : Fin n → ℝ) :
      ‖WithLp.toLp p a‖ ^ (p : ℝ) = ∑ i, ‖a i‖ ^ (p : ℝ) := by
    rw [PiLp.norm_eq_sum hpr, one_div]
    exact Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) hpr.ne'
  rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (z := (p : ℝ)) hpr.ne', hsum]
  simp only [norm_norm, norm_rpow_eq_integral_norm_rpow (ENNReal.coe_ne_zero.mp hp)]
  refine (integral_congr_ae ?_).trans (integral_finsetSum _ fun i _ ↦
    (Lp.memLp (x i)).integrable_norm_rpow hp ENNReal.coe_ne_top)
  filter_upwards [coeFn_latticePSum p x] with t ht
  rw [ht, norm_norm, hsum]

/-- In Lᵖ, the norm of the lattice p-sum equals the ℓᵖ norm of the individual norms.
For p = ∞ this says that essential suprema commute with finite maxima of moduli. -/
theorem norm_latticePSum (x : Fin n → Lp ℝ p μ) :
    ‖latticePSum p x‖ = ‖WithLp.toLp p (fun i ↦ ‖x i‖)‖ := by
  cases p using ENNReal.recTopCoe
  case coe => exact norm_latticePSum_coe x
  refine le_antisymm ?_ ((concaveWith_top_id.2 n x).trans_eq (one_mul _))
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [coeFn_latticePSum ∞ x,
    ae_all_iff.mpr fun i ↦ ae_le_lpNorm_exponent_top (Lp.memLp (x i))] with t ht hx
  rw [ht, norm_norm]
  exact norm_le_norm_of_abs_le_abs fun i ↦ (hx i).trans (le_abs_self _)

/-- Lᵖ is r-convex with constant one whenever 1 ≤ r ≤ p. -/
theorem convexWith_of_le {r : ℝ≥0∞} [Fact (1 ≤ r)] (hrp : r ≤ p) :
    IsPConvexWith r 1 (Lp ℝ p μ) :=
  ConvexWith.of_le ⟨zero_le_one, fun _ x ↦ by
    simpa only [ContinuousLinearMap.id_apply, one_mul] using (norm_latticePSum x).le⟩ hrp

/-- Lᵖ is q-concave with constant one whenever p ≤ q ≤ ∞. -/
theorem concaveWith_of_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q) :
    IsQConcaveWith q 1 (Lp ℝ p μ) :=
  ConcaveWith.of_le ⟨zero_le_one, fun _ x ↦ by
    simpa only [ContinuousLinearMap.id_apply, one_mul] using (norm_latticePSum x).ge⟩ hpq

variable (μ p)

/-- For every measure μ and 1 ≤ p ≤ ∞, Lᵖ(μ) is p-convex. -/
theorem isPConvex : IsPConvex p (Lp ℝ p μ) :=
  ⟨1, convexWith_of_le le_rfl⟩

/-- For every measure μ and 1 ≤ p ≤ ∞, Lᵖ(μ) is p-concave. -/
theorem isQConcave : IsQConcave p (Lp ℝ p μ) :=
  ⟨1, concaveWith_of_le le_rfl⟩

end MeasureTheory.Lp
