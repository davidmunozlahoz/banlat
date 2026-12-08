/-
Authors: Raúl Enrique Pariente-Martín
-/

import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Complemented embeddings from approximate left inverses

Let `E` be a real Banach space, let `X` be a real normed space, and let
`S : E → X` and `T : X → E` be continuous linear maps. Write `I_E` for the
identity on `E`. If `‖T ∘ S - I_E‖ < 1`, then `S` has a
continuous linear left inverse and its range is closed and complemented in `X`.

Now let `X` be a real Banach space, let `(fₙ)` be a norm-bounded sequence
in `X`, and let `eₙ` be the `n`-th canonical unit vector of real `ℓ¹`.
Suppose there exist a continuous linear map `T : X → ℓ¹` and a real number
`0 ≤ δ < 1` such that `‖T fₙ - eₙ‖ ≤ δ` for every `n`. Then `(fₙ)` is
equivalent to the canonical basis of `ℓ¹` and its closed linear span is
complemented in `X`. This is
`ContinuousLinearMap.exists_equiv_span_closure_of_norm_basis_error_le`.
-/

open scoped ENNReal lp

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Let `E` be a Banach space, let `F` be a normed space, and let
`U : E → F` and `T : F → E` be continuous linear maps. Write `I_E` for the
identity on `E`. If `‖T ∘ U - I_E‖ < 1`, then `U` admits
a continuous linear left inverse. In particular, `U` is injective and its
range is a closed, complemented subspace of `F`. -/
theorem hasLeftInverse_and_closedComplemented_range_of_norm_comp_sub_id_lt
    (U : E →L[𝕜] F) (T : F →L[𝕜] E)
    (h : ‖T.comp U - ContinuousLinearMap.id 𝕜 E‖ < 1) :
    U.HasLeftInverse ∧ U.range.ClosedComplemented := by
  have hnorm : ‖(1 : E →L[𝕜] E) - T.comp U‖ < 1 := by
    change ‖ContinuousLinearMap.id 𝕜 E - T.comp U‖ < 1
    rwa [norm_sub_rev]
  have hunit : IsUnit (T.comp U) := by
    simpa only [Units.val_oneSub, sub_sub_self] using
      (Units.oneSub (1 - T.comp U) hnorm).isUnit
  obtain ⟨v, hv⟩ := hunit
  have hleft : U.HasLeftInverse := by
    apply HasLeftInverse.of_comp (g := T)
    rw [← hv]
    exact (ContinuousLinearEquiv.ofUnit v).hasLeftInverse
  exact ⟨hleft, hleft.closedComplemented_range⟩

omit [CompleteSpace E] in
/-- Let `T : ℓ¹(ℕ, 𝕜) → X` be a continuous linear map into a normed space,
and let `eₙ` be the `n`-th canonical unit vector. If `C ≥ 0` and
`‖T eₙ‖ ≤ C` for every `n`, then the operator norm of `T` is at most `C`. -/
theorem opNorm_le_of_norm_single_le (U : ℓ¹(ℕ, 𝕜) →L[𝕜] E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ, ‖U (lp.single 1 n (1 : 𝕜))‖ ≤ C) : ‖U‖ ≤ C := by
  refine U.opNorm_le_bound hC fun a ↦ ?_
  have hnorm : HasSum (fun n : ℕ ↦ ‖a n‖) ‖a‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      lp.hasSum_norm (p := 1) (by norm_num) a
  refine (U.hasSum (lp.hasSum_single (by simp) a)).norm_le_of_bounded
    (hnorm.mul_left C) fun n ↦ ?_
  have heq : lp.single 1 n (a n) = a n • (lp.single 1 n (1 : 𝕜) : ℓ¹(ℕ, 𝕜)) := by
    simpa only [smul_eq_mul, mul_one] using
      lp.single_smul (E := fun _ : ℕ ↦ 𝕜) 1 n (a n) (1 : 𝕜)
  rw [heq, map_smul, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg _)).trans_eq (mul_comm _ _)

omit [CompleteSpace E] in
/-- Let `𝕜` be a complete normed field, let `E` be a normed space over `𝕜`, and
let `U : ℓ¹(ℕ, 𝕜) → E` and `T : E → ℓ¹(ℕ, 𝕜)` be continuous linear maps.
Write `eₙ` for the `n`-th canonical unit vector of `ℓ¹(ℕ, 𝕜)`.
If `‖T (U eₙ) - eₙ‖ ≤ δ` for every `n` and some `0 ≤ δ < 1`, then `U` has
a continuous linear left inverse and its range is closed and complemented in `E`. -/
theorem hasLeftInverse_and_closedComplemented_range_of_norm_basis_error_le
    [CompleteSpace 𝕜] (U : ℓ¹(ℕ, 𝕜) →L[𝕜] E) (T : E →L[𝕜] ℓ¹(ℕ, 𝕜))
    {δ : ℝ} (hδ : 0 ≤ δ) (hδone : δ < 1)
    (herror : ∀ n : ℕ,
      ‖T (U (lp.single 1 n (1 : 𝕜))) - lp.single 1 n (1 : 𝕜)‖ ≤ δ) :
    U.HasLeftInverse ∧ U.range.ClosedComplemented := by
  apply hasLeftInverse_and_closedComplemented_range_of_norm_comp_sub_id_lt U T
  refine (opNorm_le_of_norm_single_le
    (T.comp U - ContinuousLinearMap.id 𝕜 ℓ¹(ℕ, 𝕜)) hδ ?_).trans_lt hδone
  intro n
  exact herror n

/-- Let `(xₙ)` be a sequence in a Banach space `E` with `‖xₙ‖ ≤ C` for every
`n`. There is a continuous linear map `S : ℓ¹(ℕ, 𝕜) → E` given by
`S a = ∑' n, a n • xₙ`. In particular, `S` sends the `n`-th canonical unit
vector to `xₙ`. -/
private noncomputable def synthesisOfNormBound (x : ℕ → E) (C : ℝ)
    (hbound : ∀ n, ‖x n‖ ≤ C) : ℓ¹(ℕ, 𝕜) →L[𝕜] E :=
  (lp.tsumCLM 𝕜 ℕ E).comp (lp.mapCLM 1 (fun n ↦ toSpanSingleton 𝕜 (x n))
    ((norm_nonneg (x 0)).trans (hbound 0)) (fun n ↦ by simpa using hbound n))

/-- Every norm-bounded sequence in a Banach space is the image of the
canonical unit vectors under a continuous linear map from `ℓ¹`. -/
theorem exists_apply_single_eq_of_isBounded (x : ℕ → E)
    (hbounded : Bornology.IsBounded (Set.range x)) :
    ∃ U : ℓ¹(ℕ, 𝕜) →L[𝕜] E, ∀ n : ℕ, U (lp.single 1 n (1 : 𝕜)) = x n := by
  obtain ⟨C, hbound⟩ := hbounded.exists_norm_le
  refine ⟨synthesisOfNormBound x C (fun n ↦ hbound _ (Set.mem_range_self n)), fun n ↦ ?_⟩
  change (∑' i, (lp.single 1 n (1 : 𝕜) : ℓ¹(ℕ, 𝕜)) i • x i) = x n
  simp [Pi.single_apply, ite_smul]

omit [CompleteSpace E] in
/-- Let `U : ℓ¹(ℕ, 𝕜) → E` be a continuous linear map with closed range,
and let `eₙ` be the `n`-th canonical unit vector. Then the range of `U`
equals the norm-closed linear span of the vectors `U eₙ`. -/
theorem range_eq_span_closure_of_isClosed (U : ℓ¹(ℕ, 𝕜) →L[𝕜] E)
    (hclosed : IsClosed (Set.range U)) :
    U.range = (Submodule.span 𝕜
      (Set.range fun n : ℕ ↦ U (lp.single 1 n (1 : 𝕜)))).topologicalClosure := by
  let S := Submodule.span 𝕜 (Set.range fun n : ℕ ↦ U (lp.single 1 n (1 : 𝕜)))
  change U.range = S.topologicalClosure
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    have hsum : HasSum (fun n : ℕ ↦ U (lp.single 1 n (a n))) (U a) :=
      U.hasSum (lp.hasSum_single (by simp) a)
    refine S.isClosed_topologicalClosure.mem_of_tendsto hsum ?_
    refine Filter.Eventually.of_forall fun t ↦ S.topologicalClosure.sum_mem fun n _ ↦ ?_
    have heq : lp.single 1 n (a n) = a n • (lp.single 1 n (1 : 𝕜) : ℓ¹(ℕ, 𝕜)) := by
      simpa only [smul_eq_mul, mul_one] using
        lp.single_smul (E := fun _ : ℕ ↦ 𝕜) 1 n (a n) (1 : 𝕜)
    rw [heq, map_smul]
    exact S.topologicalClosure.smul_mem _ (S.le_topologicalClosure
      (Submodule.subset_span (Set.mem_range_self n)))
  · apply S.topologicalClosure_minimal _ hclosed
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨lp.single 1 n (1 : 𝕜), rfl⟩

/-- Let `𝕜` be a complete normed field, let `E` be a Banach space over `𝕜`,
and let `(xₙ)` be a norm-bounded sequence in `E`. Write `eₙ` for the `n`-th
canonical unit vector of `ℓ¹(ℕ, 𝕜)`. Suppose that a bounded linear map
`T : E → ℓ¹(ℕ, 𝕜)` satisfies `‖T xₙ - eₙ‖ ≤ δ` for every `n` and some
`0 ≤ δ < 1`. If `M` is the norm-closed linear span of `(xₙ)`, then there is
a bounded linear bijection `U : ℓ¹(ℕ, 𝕜) → M` with bounded inverse such that
`U eₙ = xₙ` for every `n`. Moreover, there is a bounded linear projection of
`E` onto `M`. -/
theorem exists_equiv_span_closure_of_norm_basis_error_le [CompleteSpace 𝕜]
    (x : ℕ → E) (hbounded : Bornology.IsBounded (Set.range x))
    (T : E →L[𝕜] ℓ¹(ℕ, 𝕜)) {δ : ℝ} (hδ : 0 ≤ δ) (hδone : δ < 1)
    (herror : ∀ n : ℕ, ‖T (x n) - lp.single 1 n (1 : 𝕜)‖ ≤ δ) :
    ∃ e : ℓ¹(ℕ, 𝕜) ≃L[𝕜] (Submodule.span 𝕜 (Set.range x)).topologicalClosure,
      (∀ n : ℕ, (e (lp.single 1 n (1 : 𝕜)) : E) = x n) ∧
      (Submodule.span 𝕜 (Set.range x)).topologicalClosure.ClosedComplemented := by
  obtain ⟨U, hU⟩ := exists_apply_single_eq_of_isBounded (𝕜 := 𝕜) x hbounded
  obtain ⟨hleft, hcompl⟩ :=
    hasLeftInverse_and_closedComplemented_range_of_norm_basis_error_le U T hδ hδone
      (fun n ↦ by rw [hU n]; exact herror n)
  have hrange : U.range = (Submodule.span 𝕜 (Set.range x)).topologicalClosure := by
    simpa only [hU] using range_eq_span_closure_of_isClosed U hleft.isClosed_range
  rw [← hrange]
  refine ⟨U.equivRange hleft.injective hleft.isClosed_range, ?_, hcompl⟩
  intro n
  change U (lp.single 1 n (1 : 𝕜)) = x n
  exact hU n

/-- Let `𝕜` be a normed field and let `(aₙ)` be a sequence in `𝕜` such that
`‖aₙ‖ ≥ c > 0` for every `n`. For `x ∈ ℓ¹(ℕ, 𝕜)`, define `D x` by
`(D x)ₙ = aₙ⁻¹ * xₙ`. Then `D : ℓ¹(ℕ, 𝕜) → ℓ¹(ℕ, 𝕜)` is a bounded linear
map with operator norm at most `c⁻¹`. If `eₙ` is the `n`-th canonical unit
vector, then `D (aₙ • eₙ) = eₙ` for every `n`. -/
private lemma exists_diagonal_inverse {diagonal : ℕ → 𝕜} {c : ℝ} (hc : 0 < c)
    (hlower : ∀ n, c ≤ ‖diagonal n‖) :
    ∃ D : ℓ¹(ℕ, 𝕜) →L[𝕜] ℓ¹(ℕ, 𝕜), ‖D‖ ≤ c⁻¹ ∧
      ∀ n : ℕ, D (diagonal n • lp.single 1 n (1 : 𝕜)) = lp.single 1 n (1 : 𝕜) := by
  have hbound (n : ℕ) : ‖toSpanSingleton 𝕜 (diagonal n)⁻¹‖ ≤ c⁻¹ := by
    rw [norm_toSpanSingleton, norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hc (hlower n)
  let D := lp.mapCLM 1 (fun n ↦ toSpanSingleton 𝕜 (diagonal n)⁻¹)
    (inv_nonneg.mpr hc.le) hbound
  refine ⟨D, lp.norm_mapCLM_le _ _ _ _, fun n ↦ ?_⟩
  have hne : diagonal n ≠ 0 := norm_pos_iff.mp (hc.trans_le (hlower n))
  ext j
  change ((diagonal n • lp.single 1 n (1 : 𝕜) : ℓ¹(ℕ, 𝕜)) j) • (diagonal j)⁻¹ =
    (lp.single 1 n (1 : 𝕜) : ℓ¹(ℕ, 𝕜)) j
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  by_cases hnj : n = j
  · subst j
    simp [hne]
  · simp [hnj]

/-- Let `𝕜` be a complete normed field, let `E` be a Banach space over `𝕜`,
and let `(xₙ)` be a norm-bounded sequence in `E`. Let
`T : E → ℓ¹(ℕ, 𝕜)` be a bounded linear map, and write `eₙ` for the `n`-th
canonical unit vector. Suppose there are scalars `(dₙ)` and constants
`c > 0` and `0 ≤ δ < 1` such that, for every `n`,
`‖dₙ‖ ≥ c` and `‖T xₙ - dₙ • eₙ‖ ≤ c * δ`. Let `M` be the norm-closed linear span of `(xₙ)`.
 Then there is a bounded linear bijection `U : ℓ¹(ℕ, 𝕜) → M` with bounded inverse
 such that `U eₙ = xₙ` for every `n`. Moreover, there is a bounded linear projection of
`E` onto `M`. -/
theorem exists_equiv_span_closure_of_norm_diagonal_error_le [CompleteSpace 𝕜]
    (x : ℕ → E) (hbounded : Bornology.IsBounded (Set.range x))
    (T : E →L[𝕜] ℓ¹(ℕ, 𝕜)) {diagonal : ℕ → 𝕜} {c δ : ℝ}
    (hc : 0 < c) (hlower : ∀ n, c ≤ ‖diagonal n‖) (hδ : 0 ≤ δ) (hδone : δ < 1)
    (herror : ∀ n : ℕ,
      ‖T (x n) - diagonal n • (lp.single 1 n (1 : 𝕜) : ℓ¹(ℕ, 𝕜))‖ ≤ c * δ) :
    ∃ e : ℓ¹(ℕ, 𝕜) ≃L[𝕜] (Submodule.span 𝕜 (Set.range x)).topologicalClosure,
      (∀ n : ℕ, (e (lp.single 1 n (1 : 𝕜)) : E) = x n) ∧
      (Submodule.span 𝕜 (Set.range x)).topologicalClosure.ClosedComplemented := by
  obtain ⟨D, hD, hdiag⟩ := exists_diagonal_inverse (𝕜 := 𝕜) (diagonal := diagonal) hc hlower
  refine exists_equiv_span_closure_of_norm_basis_error_le
    (𝕜 := 𝕜) x hbounded (D.comp T) hδ hδone ?_
  intro n
  change ‖D (T (x n)) - lp.single 1 n (1 : 𝕜)‖ ≤ δ
  calc
    _ = ‖D (T (x n) - diagonal n • (lp.single 1 n (1 : 𝕜) : ℓ¹(ℕ, 𝕜)))‖ := by
      rw [map_sub, hdiag n]
    _ ≤ ‖D‖ * ‖T (x n) - diagonal n • (lp.single 1 n (1 : 𝕜) : ℓ¹(ℕ, 𝕜))‖ :=
      D.le_opNorm _
    _ ≤ c⁻¹ * (c * δ) :=
      mul_le_mul hD (herror n) (norm_nonneg _) (inv_nonneg.mpr hc.le)
    _ = δ := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

end ContinuousLinearMap
