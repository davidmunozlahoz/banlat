/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.Disjoint

/-!
# Disjointification of positive sequences

Let `(xₙ)` be a sequence of positive vectors in a real vector lattice, and let
`e ≥ 0` satisfy `xₙ ≤ 2^n • e` for every `n`. For each `n`, set
`uₙ = (xₙ - 4^n • ∑_{i=0}^{n-1} xᵢ - 2⁻ⁿ • e)⁺`.
The theorem `pairwise_isVLDisjoint_dyadic_posPart` shows that `(uₙ)` is
pairwise disjoint.
-/

open Finset

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [VectorLattice E]

/-- If `z ≤ 2^n • e` and `e ≥ 0`, then `4⁻ⁿ • z ≤ 2⁻ᵏ • e` for `k ≤ n`. -/
private lemma dyadic_smul_le {z e : E} (he : 0 ≤ e) {k n : ℕ} (hkn : k ≤ n)
    (hz : z ≤ (2 : ℝ) ^ n • e) :
    ((4 : ℝ) ^ n)⁻¹ • z ≤ ((2 : ℝ) ^ k)⁻¹ • e := by
  have hscale : ((4 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    have hfour : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [hfour, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  calc
    _ ≤ ((4 : ℝ) ^ n)⁻¹ • ((2 : ℝ) ^ n • e) :=
      smul_le_smul_of_nonneg_left hz (by positivity)
    _ = ((2 : ℝ) ^ n)⁻¹ • e := by rw [smul_smul, hscale]
    _ ≤ ((2 : ℝ) ^ k)⁻¹ • e := smul_le_smul_of_nonneg_right
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hkn)) he

/-- Let `(xₙ)` be a sequence of positive vectors in a real vector lattice,
and let `e ≥ 0` satisfy `xₙ ≤ 2^n • e` for every `n`. For each `n`, set
`uₙ = (xₙ - 4^n • ∑_{i=0}^{n-1} xᵢ - 2⁻ⁿ • e)⁺`. If `k < n`, then `uₖ`
and `uₙ` are disjoint. -/
private lemma isVLDisjoint_dyadic_posPart_of_lt {x : ℕ → E} {e : E}
    (hx : ∀ n, 0 ≤ x n) (he : 0 ≤ e) (hbound : ∀ n, x n ≤ (2 : ℝ) ^ n • e)
    {k n : ℕ} (hkn : k < n) : IsVLDisjoint
      (x n - (4 : ℝ) ^ n • ∑ i ∈ range n, x i - ((2 : ℝ) ^ n)⁻¹ • e)⁺
      (x k - (4 : ℝ) ^ k • ∑ i ∈ range k, x i - ((2 : ℝ) ^ k)⁻¹ • e)⁺ := by
  have hsum : x k ≤ ∑ i ∈ range n, x i :=
    single_le_sum (fun i _ ↦ hx i) (mem_range.mpr hkn)
  refine ((isVLDisjoint_posPart_sub_smul (x n) (x k)
    (by positivity : 0 < (4 : ℝ) ^ n)).mono_left ?_).mono_right ?_
  · rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
    apply posPart_mono
    exact (sub_le_self _ (smul_nonneg (by positivity) he)).trans
      (sub_le_sub_left (smul_le_smul_of_nonneg_left hsum (by positivity)) _)
  · rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]
    apply posPart_mono
    exact (sub_le_sub_right (sub_le_self _
      (smul_nonneg (by positivity) (sum_nonneg fun i _ ↦ hx i))) _).trans
      (sub_le_sub_left (dyadic_smul_le he hkn.le (hbound n)) _)

/-- **Disjointification Lemma.** Let `(xₙ)` be a sequence of positive vectors
in a real vector lattice, and let `e ≥ 0` satisfy `xₙ ≤ 2^n • e` for every `n`.
For each `n`, set `uₙ = (xₙ - 4^n • ∑_{i=0}^{n-1} xᵢ - 2⁻ⁿ • e)⁺`,
where the sum is empty when `n = 0`. Then `(uₙ)` is pairwise disjoint. -/
theorem pairwise_isVLDisjoint_dyadic_posPart {x : ℕ → E} {e : E}
    (hx : ∀ n, 0 ≤ x n) (he : 0 ≤ e) (hbound : ∀ n, x n ≤ (2 : ℝ) ^ n • e) :
    Pairwise fun n k ↦ IsVLDisjoint
      (x n - (4 : ℝ) ^ n • ∑ i ∈ range n, x i - ((2 : ℝ) ^ n)⁻¹ • e)⁺
      (x k - (4 : ℝ) ^ k • ∑ i ∈ range k, x i - ((2 : ℝ) ^ k)⁻¹ • e)⁺ := by
  intro n k hne
  rcases lt_or_gt_of_ne hne with hnk | hkn
  · exact isVLDisjoint_comm.mp (isVLDisjoint_dyadic_posPart_of_lt hx he hbound hnk)
  · exact isVLDisjoint_dyadic_posPart_of_lt hx he hbound hkn
