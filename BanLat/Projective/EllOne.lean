/-
Authors: Pedro Tradacete
-/

import BanLat.Preliminaries.Quotient
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Lifting operators from real summable families

Operators from real `ℓ¹` lift through metric quotient maps with operator norm smaller than `c`
times the operator norm of the original operator, for any `c > 1`. Every real Banach space is a
metric quotient of the space of summable sequences indexed by its closed unit ball.
-/

noncomputable section

universe u

open scoped lp

namespace ContinuousLinearMap

variable {A X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- For `v : A → X` with norm bounded image, the induced operator from `ℓ¹(A, ℝ)` that sends each
coordinate vector to the corresponding vector in `v`. -/
private def ellOneCombination (v : A → X) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ a, ‖v a‖ ≤ C) : ℓ¹(A, ℝ) →L[ℝ] X :=
  (lp.tsumCLM ℝ A X).comp (lp.mapCLM 1 (fun a ↦ toSpanSingleton ℝ (v a))
    hC (fun a ↦ by simpa using hv a))

/-- If every vector in `v : A → X` has norm at most `C`, then the induced `ℓ¹` operator
has norm at most `C`. -/
private lemma norm_ellOneCombination_le (v : A → X) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ a, ‖v a‖ ≤ C) : ‖ellOneCombination v hC hv‖ ≤ C :=
  (opNorm_comp_le _ _).trans ((mul_le_mul lp.norm_tsumCLM_le
    (lp.norm_mapCLM_le 1 _ hC _) (norm_nonneg _) zero_le_one).trans_eq (one_mul C))

/-- The `ℓ¹` induced operator defined by `ellOneCombination` sends a single-coordinate vector
to the corresponding scalar multiple of its assigned vector. -/
private lemma ellOneCombination_single [DecidableEq A] (v : A → X) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ a, ‖v a‖ ≤ C) (a : A) (r : ℝ) :
    ellOneCombination v hC hv (lp.single 1 a r) = r • v a := by
  change (∑' b : A, (lp.single 1 a r : ℓ¹(A, ℝ)) b • v b) = r • v a
  simp [lp.single_apply, Pi.single_apply]

/-- The canonical operator from `ℓ¹` over the closed unit ball of `X` to `X` mapping the
coordinate vector associated to `x : B_X` precisely to `x`. -/
private def ellOneCover : ℓ¹(Metric.closedBall (0 : X) 1, ℝ) →L[ℝ] X :=
  ellOneCombination Subtype.val zero_le_one
    (fun a ↦ mem_closedBall_zero_iff.mp a.property)

/-- Every vector in `X` has a preimage under `ellOneCover` with the same norm. -/
private lemma ellOneCover_preimage (x : X) :
    ∃ a, ellOneCover a = x ∧ ‖a‖ = ‖x‖ := by
  classical
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  let u : Metric.closedBall (0 : X) 1 :=
    ⟨‖x‖⁻¹ • x, mem_closedBall_zero_iff.mpr (le_of_eq (norm_smul_inv_norm hx))⟩
  refine ⟨lp.single 1 u ‖x‖, ?_, ?_⟩
  · simp [ellOneCover, ellOneCombination_single, u, smul_smul, norm_ne_zero_iff.mpr hx]
  · simp [lp.norm_single zero_lt_one]

/-- Every real Banach space is a quotient of `ℓ¹` over its closed unit ball, with
preimages having exactly the same norm. -/
theorem exists_ellOne_quotient :
    ∃ q : ℓ¹(Metric.closedBall (0 : X) 1, ℝ) →L[ℝ] X,
      ‖q‖ ≤ 1 ∧ ∀ x, ∃ a, q a = x ∧ ‖a‖ = ‖x‖ :=
  ⟨ellOneCover, norm_ellOneCombination_le _ zero_le_one _, ellOneCover_preimage⟩

variable {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace X] in
/-- Given an operator `T : ℓ¹(A, ℝ) → Y`, a metric quotient map `q : X → Y` admits a preimage of
every vector arising from the coordinates through `T` with norm at most `c * ‖T‖`, for any
`c > 1`. -/
private lemma exists_lift_single [DecidableEq A] (q : X →L[ℝ] Y)
    (hq : NormedAddGroupHom.IsQuotient q.toNormedAddGroupHom)
    (T : ℓ¹(A, ℝ) →L[ℝ] Y) (hT : T ≠ 0) {c : ℝ} (hc : 1 < c) (a : A) :
    ∃ x, q x = T (lp.single 1 a 1) ∧ ‖x‖ ≤ c * ‖T‖ := by
  obtain ⟨x, hx, hxn⟩ := hq.norm_lift
    (mul_pos (sub_pos.mpr hc) (norm_pos_iff.mpr hT)) (T (lp.single 1 a 1))
  refine ⟨x, hx, hxn.le.trans ?_⟩
  rw [sub_mul, one_mul, ← add_sub_assoc, sub_le_iff_le_add, add_comm (c * ‖T‖),
    add_le_add_iff_right]
  simpa [lp.norm_single zero_lt_one] using T.le_opNorm (lp.single 1 a 1)

/-- If `q : X → Y` sends each assigned vector to the corresponding coordinate image under
`T : ℓ¹(A, ℝ) → Y`, then composing `q` with `ellOneCombination` gives `T`. -/
private lemma comp_ellOneCombination [DecidableEq A] (q : X →L[ℝ] Y)
    (T : ℓ¹(A, ℝ) →L[ℝ] Y) (v : A → X) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ a, ‖v a‖ ≤ C) (hqv : ∀ a, q (v a) = T (lp.single 1 a 1)) :
    q.comp (ellOneCombination v hC hv) = T := by
  apply lp.ext_continuousLinearMap (by simp)
  intro a
  ext
  simpa [ellOneCombination_single] using hqv a

/-- Operators from real `ℓ¹` lift through metric quotients with operator norm smaller than `c`
times the operator norm of the original operator, for any `c > 1`. -/
theorem exists_lift_ellOne (q : X →L[ℝ] Y)
    (hq : NormedAddGroupHom.IsQuotient q.toNormedAddGroupHom)
    (T : ℓ¹(A, ℝ) →L[ℝ] Y) {c : ℝ} (hc : 1 < c) :
    ∃ S : ℓ¹(A, ℝ) →L[ℝ] X, q.comp S = T ∧ ‖S‖ ≤ c * ‖T‖ := by
  classical
  by_cases hT : T = 0
  · exact ⟨0, by simp only [hT, comp_zero, norm_zero, mul_zero, le_refl, and_self]⟩
  choose v hqv hv using exists_lift_single q hq T hT hc
  have hC : 0 ≤ c * ‖T‖ := mul_nonneg (zero_lt_one.trans hc).le (norm_nonneg T)
  exact ⟨ellOneCombination v hC hv, comp_ellOneCombination q T v hC hv hqv,
    norm_ellOneCombination_le v hC hv⟩

end ContinuousLinearMap
