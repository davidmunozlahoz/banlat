/-
Authors: Alberto Salguero Alarcón
-/

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Goldstine's theorem

We state and prove **Goldstine's theorem**: given a normed space `E`,
the canonical inclusion from `E` into its bidual takes the closed unit ball of `E`
to a weak-star dense subset of the closed unit ball of the bidual.
-/

noncomputable section

open Set

namespace NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical inclusion of a normed space in its bidual equipped with the weak-star topology. -/
def weakBidualInclusion : E →L[ℝ] WeakDual ℝ (StrongDual ℝ E) :=
  (inclusionInDoubleDualWeak ℝ E).comp (toWeakSpaceCLM ℝ E)

/-- Given a vector `x` of a normed space, its image in the bidual under the
canonical inclusion is defined by evaluation `φ ↦ φ x`. -/
@[simp] theorem weakBidualInclusion_apply (x : E) (φ : StrongDual ℝ E) :
    weakBidualInclusion x φ = φ x := rfl

/-- Given a normed space `E`, every element of the closed unit ball of its bidual
lies in the weak-star closure of the image of the closed unit ball of `E` under
the canonical inclusion. -/
theorem mem_closure_image_unitBall (ψ : WeakDual ℝ (StrongDual ℝ E))
    (hψ : ‖WeakDual.toStrongDual ψ‖ ≤ 1) :
    ψ ∈ closure ((weakBidualInclusion (E := E)) '' Metric.closedBall (0 : E) 1) := by
  let : LocallyConvexSpace ℝ (WeakDual ℝ (StrongDual ℝ E)) := by
    exact WeakBilin.locallyConvexSpace (𝕜 := ℝ) (E := StrongDual ℝ (StrongDual ℝ E))
      (F := StrongDual ℝ E) (B := topDualPairing ℝ (StrongDual ℝ E))
  by_contra hnot
  have hi : Convex ℝ ((weakBidualInclusion (E := E)) '' Metric.closedBall (0 : E) 1) :=
    (convex_closedBall (0 : E) 1).linear_image (weakBidualInclusion (E := E)).toLinearMap
  have hc := Convex.closure (𝕜 := ℝ) (E := WeakDual ℝ (StrongDual ℝ E)) hi
  obtain ⟨Φ, r, hlt, hgt⟩ := geometric_hahn_banach_closed_point hc isClosed_closure hnot
  obtain ⟨φ, hφ⟩ := LinearMap.dualEmbedding_surjective (𝕜 := ℝ)
    (E := StrongDual ℝ (StrongDual ℝ E)) (F := StrongDual ℝ E)
    (topDualPairing ℝ (StrongDual ℝ E)) (by exact Φ)
  have heval (θ : WeakDual ℝ (StrongDual ℝ E)) : Φ θ = θ φ := by
    rw [← hφ]
    rfl
  have hx (x : E) (hx : ‖x‖ ≤ 1) : φ x < r := by
    have hxmem : x ∈ Metric.closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr hx
    have h := hlt (weakBidualInclusion x) (subset_closure (mem_image_of_mem _ hxmem))
    simpa only [heval, weakBidualInclusion_apply] using h
  have hr : 0 < r := by simpa only [map_zero] using hx 0 (by simp)
  have hφnorm : ‖φ‖ ≤ r := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hr.le
    intro x hxn
    have hupper := hx x hxn.le
    have hlower := hx (-x) (by simpa only [norm_neg] using hxn.le)
    rw [map_neg] at hlower
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, hupper.le⟩
  have hψφ : ψ φ ≤ r :=
    (le_abs_self _).trans (((WeakDual.toStrongDual ψ).le_opNorm φ).trans
      ((mul_le_of_le_one_left (norm_nonneg φ) hψ).trans hφnorm))
  rw [heval] at hgt
  exact (not_lt_of_ge hψφ) hgt

/-- **Goldstine's theorem**. Given a normed space `E`,
the weak-star closure of the image of the closed unit ball
of `E` under the canonical inclusion into its bidual is exactly the
closed unit ball of the bidual. -/
theorem closure_image_unitBall :
    closure ((weakBidualInclusion (E := E)) '' Metric.closedBall (0 : E) 1) =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (StrongDual ℝ E)) 1 := by
  apply Set.Subset.antisymm
  · apply closure_minimal ?_ (WeakDual.isClosed_closedBall _ _)
    rintro _ ⟨x, hx, rfl⟩
    apply mem_closedBall_zero_iff.mpr
    exact (NormedSpace.double_dual_bound ℝ E x).trans (mem_closedBall_zero_iff.mp hx)
  · intro ψ hψ
    exact mem_closure_image_unitBall ψ
      ((mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))).mp hψ)

/-- **Goldstine's theorem for open balls**. Every element of the bidual of `E`
of norm less than `r` lies in the weak-star closure of the image of the open ball
of radius `r` in `E` under the canonical inclusion into the bidual. -/
theorem bidual_mem_closure_image_openBall
    (F : StrongDual ℝ (StrongDual ℝ E)) {r : ℝ} (hr : ‖F‖ < r) :
    StrongDual.toWeakDual F ∈ closure
      ((weakBidualInclusion (E := E)) '' Metric.ball 0 r) := by
  obtain ⟨a, hFa, har⟩ := exists_between hr
  have ha : 0 < a := (norm_nonneg F).trans_lt hFa
  have hunit : ‖a⁻¹ • F‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro φ
    change ‖a⁻¹ * F φ‖ ≤ 1 * ‖φ‖
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), one_mul]
    have hb : a⁻¹ * ‖F‖ ≤ 1 := (inv_mul_le_iff₀ ha).mpr (by simpa using hFa.le)
    calc
      a⁻¹ * ‖F φ‖ ≤ a⁻¹ * (‖F‖ * ‖φ‖) :=
        mul_le_mul_of_nonneg_left (F.le_opNorm φ) (inv_nonneg.mpr ha.le)
      _ = (a⁻¹ * ‖F‖) * ‖φ‖ := (mul_assoc _ _ _).symm
      _ ≤ ‖φ‖ := mul_le_of_le_one_left (norm_nonneg φ) hb
  have hclosure := mem_closure_image_unitBall
    (StrongDual.toWeakDual (a⁻¹ • F)) hunit
  have hm := image_closure_subset_closure_image
    (continuous_const_smul a : Continuous (fun θ : WeakDual ℝ (StrongDual ℝ E) ↦ a • θ))
    (mem_image_of_mem (fun θ : WeakDual ℝ (StrongDual ℝ E) ↦ a • θ) hclosure)
  have heq : a • StrongDual.toWeakDual (a⁻¹ • F) = StrongDual.toWeakDual F := by
    rw [map_smul, smul_inv_smul₀ ha.ne']
  have hm' : StrongDual.toWeakDual F ∈ closure
      ((fun θ : WeakDual ℝ (StrongDual ℝ E) ↦ a • θ) ''
        (weakBidualInclusion (E := E)) '' Metric.closedBall 0 1) := by
    simpa only [heq] using hm
  apply closure_mono (s := (fun θ : WeakDual ℝ (StrongDual ℝ E) ↦ a • θ) ''
    (weakBidualInclusion (E := E)) '' Metric.closedBall 0 1) ?_ hm'
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨a • x, ?_, ?_⟩
  · apply mem_ball_zero_iff.mpr
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_le_of_le_one_right ha.le (mem_closedBall_zero_iff.mp hx)).trans_lt har
  · exact map_smul _ _ _

/-- The image of a normed space `E` under the canonical inclusion is weak-star dense
in its bidual. -/
theorem denseRange_weakBidualInclusion : DenseRange (weakBidualInclusion (E := E)) :=
  fun ψ ↦ closure_mono (image_subset_range _ _)
    (bidual_mem_closure_image_openBall (WeakDual.toStrongDual ψ) (lt_add_one _))

/-! ## Pulling down from the bidual

Given `F` in the bidual of `E` with `‖F‖ ≤ r` and a finite set `s` of
functionals on `E`, we seek `x` in `E` with `‖x‖ ≤ r` such that
`|φ x - F φ| < δ` for every `φ ∈ s`, where `δ > 0` is arbitrarily small.

If `‖F‖ < r`, we can even find `x` with `‖x‖ < r` such that
`φ x = F φ` for every `φ ∈ s`.
-/

/-- Given `F` in the bidual of `E` of norm at most `r`, a finite set
`s` of functionals on `E` and `δ > 0`, there exists `x` in `E` with
`‖x‖ ≤ r` such that `|φ x - F φ| < δ` for every `φ ∈ s`. -/
theorem exists_closedBall_finite_dual_approximation
    (F : StrongDual ℝ (StrongDual ℝ E)) {r : ℝ} (hr : ‖F‖ ≤ r)
    (s : Finset (StrongDual ℝ E)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : E, ‖x‖ ≤ r ∧ ∀ φ ∈ s, |φ x - F φ| < δ := by
  classical
  by_cases hr0 : r = 0
  · have hF : F = 0 := (norm_le_zero_iff (a := F)).mp (hr.trans_eq hr0)
    exact ⟨0, by simp [hr0], fun φ _ ↦ by simp [hF, hδ]⟩
  let U : Set (WeakDual ℝ (StrongDual ℝ E)) :=
    {θ | ∀ φ ∈ s, |θ φ - F φ| < δ}
  have hU : IsOpen U := by
    simpa only [U, ofPred_forall, Pi.sub_apply] using (isOpen_biInter_finset (s := s)
      (fun φ _ ↦ isOpen_lt
        ((WeakDual.eval_continuous φ).sub continuous_const).abs continuous_const))
  have hF : F ∈ closure (Metric.ball 0 r) :=
    (closure_ball (0 : StrongDual ℝ (StrongDual ℝ E)) hr0).symm.subset
      ((mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))).mpr hr)
  have hFU : StrongDual.toWeakDual F ∈ U := by
    intro φ _
    change |F φ - F φ| < δ
    simpa only [sub_self, abs_zero] using hδ
  obtain ⟨G, hGU, hG⟩ := mem_closure_iff.mp hF _
    (hU.preimage NormedSpace.Dual.toWeakDual_continuous) hFU
  obtain ⟨_, hθU, x, hx, rfl⟩ := mem_closure_iff.mp
    (bidual_mem_closure_image_openBall G
      ((mem_ball_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))).mp hG)) U hU hGU
  exact ⟨x, (mem_ball_zero_iff.mp hx).le, hθU⟩

/-- *Helly's theorem*: Given `F` in the bidual of `E` of norm less than `r` and a finite set `s` of
functionals on `E`, there exists `x` in `E` with `‖x‖ < r` such that `φ x = F φ`
for every `φ ∈ s`. -/
theorem exists_openBall_finite_dual_interpolation
    (F : StrongDual ℝ (StrongDual ℝ E)) {r : ℝ} (hr : ‖F‖ < r)
    (s : Finset (StrongDual ℝ E)) :
    ∃ x : E, ‖x‖ < r ∧ ∀ φ ∈ s, φ x = F φ := by
  classical
  let T : E →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun φ : s ↦ φ.val.toLinearMap
  let P (θ : WeakDual ℝ (StrongDual ℝ E)) : s → ℝ := fun φ ↦ θ φ.val
  have hP : Continuous P := continuous_pi fun φ ↦ WeakDual.eval_continuous φ.val
  -- The range of T is closed, so it contains every tuple of bidual evaluations.
  have hmem (θ : WeakDual ℝ (StrongDual ℝ E)) : P θ ∈ T.range :=
    denseRange_weakBidualInclusion.induction_on (p := fun ψ ↦ P ψ ∈ T.range) θ
      (T.range.closed_of_finiteDimensional.preimage hP) (fun x ↦ ⟨x, rfl⟩)
  let Q (θ : WeakDual ℝ (StrongDual ℝ E)) : T.range := ⟨P θ, hmem θ⟩
  have hQ : Continuous Q := hP.subtype_mk hmem
  obtain ⟨S, hS⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict T)
  -- Reserve enough of the norm bound to correct the evaluations using S.
  obtain ⟨a, hFa, har⟩ := exists_between hr
  let b := Q (StrongDual.toWeakDual F)
  let U := {θ | ‖S (b - Q θ)‖ < r - a}
  have hU : IsOpen U := isOpen_lt
    (S.continuous_of_finiteDimensional.comp (continuous_const.sub hQ)).norm continuous_const
  have hb : StrongDual.toWeakDual F ∈ U := by
    simpa only [U, mem_ofPred_eq, b, sub_self, map_zero, norm_zero] using sub_pos.mpr har
  obtain ⟨_, hθ, x, hx, rfl⟩ := mem_closure_iff.mp
    (bidual_mem_closure_image_openBall F hFa) U hU hb
  let d := b - T.rangeRestrict x
  have hd : ‖S d‖ < r - a := hθ
  have hnorm : ‖x + S d‖ < r :=
    (norm_add_le _ _).trans_lt ((add_lt_add (mem_ball_zero_iff.mp hx) hd).trans_eq
      (add_sub_cancel _ _))
  have heq : T.rangeRestrict (x + S d) = b := by
    rw [map_add, show T.rangeRestrict (S d) = d from LinearMap.congr_fun hS d]
    exact add_sub_cancel _ _
  exact ⟨x + S d, hnorm, fun φ hφ ↦
    congrArg (fun y : T.range ↦ y.val ⟨φ, hφ⟩) heq⟩

end NormedSpace
