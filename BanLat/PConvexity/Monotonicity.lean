/-
Authors: Pedro Tradacete
-/

import BanLat.PConvexity.Basic

/-!
# Monotonicity of convexity exponents

Decreasing the exponent preserves operator convexity and every admissible constant.
In particular, a p-convex Banach lattice is q-convex whenever `1 ≤ q ≤ p`, including
the endpoint exponents one and infinity.
-/

open scoped ENNReal Topology

noncomputable section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : E →L[ℝ] X}

private lemma latticePSum_le_of_scalar_bound {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {n : ℕ} (x : Fin n → X) (w : Fin n → ℝ) (K : ℝ)
    (h : ∀ a : Fin n → ℝ,
      ‖WithLp.toLp q a‖ ≤ K * ‖WithLp.toLp p (fun i ↦ w i * a i)‖) :
    latticePSum q x ≤ K • latticePSum p (fun i ↦ w i • x i) := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  have hfun : pSumFunction q n ≤ K • PosHomFunction.comp (pSumFunction p n)
      (fun i ↦ w i • PosHomFunction.coordinate i) := h
  have hcalc := (PosHomFunction.functionalCalculus x).monotone hfun
  simpa only [latticePSum, map_smul, ← PosHomFunction.functionalCalculus_comp,
    PosHomFunction.functionalCalculus_coordinate] using hcalc

omit [Fact (1 ≤ p)] in
private lemma norm_toLp_rpow {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : 0 < p.toReal) (t : ℝ) :
    ‖WithLp.toLp p (fun i ↦ a i ^ t)‖ =
      (∑ i, a i ^ (t * p.toReal)) ^ (1 / p.toReal) := by
  simp only [PiLp.norm_eq_sum hp,
    Real.norm_of_nonneg (Real.rpow_nonneg (ha _) _), ← Real.rpow_mul (ha _)]

omit [Fact (1 ≤ p)] in
private lemma scalar_holder_bound {q : ℝ≥0∞} {r : ℝ}
    (hpqr : p.toReal.HolderTriple r q.toReal) {n : ℕ} (a b : Fin n → ℝ) :
    ‖WithLp.toLp q (fun i ↦ a i * b i)‖ ≤
      ‖WithLp.toLp p a‖ * (∑ i, |b i| ^ r) ^ (1 / r) := by
  have h := NNReal.coe_le_coe.mpr (NNReal.Lr_le_Lp_mul_Lq Finset.univ
    (fun i ↦ ⟨|a i|, abs_nonneg _⟩) (fun i ↦ ⟨|b i|, abs_nonneg _⟩) hpqr)
  simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_sum, NNReal.coe_mk,
    PiLp.norm_eq_sum hpqr.pos, PiLp.norm_eq_sum hpqr.pos', Real.norm_eq_abs,
    abs_mul] using! h

omit [Fact (1 ≤ p)] in
private lemma rescaling_mul {q r : ℝ} (hpqr : p.toReal.HolderTriple r q)
    {a : ℝ} (ha : 0 < a) :
    a ^ (-(q / r)) * a = a ^ (q / p.toReal) := by
  rw [← Real.rpow_add_one ha.ne']
  congr 1
  linear_combination -q * hpqr.inv_add_inv_eq_inv - mul_inv_cancel₀ hpqr.ne_zero'

omit [Fact (1 ≤ p)] in
private lemma scalar_rescaling_bound {q : ℝ≥0∞} {r : ℝ}
    (hpqr : p.toReal.HolderTriple r q.toReal) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (y : Fin n → ℝ) :
    ‖WithLp.toLp q y‖ ≤ (∑ i, a i ^ q.toReal) ^ (1 / r) *
      ‖WithLp.toLp p (fun i ↦ a i ^ (-(q.toReal / r)) * y i)‖ := by
  have h := scalar_holder_bound hpqr
    (fun i ↦ a i ^ (-(q.toReal / r)) * y i) (fun i ↦ a i ^ (q.toReal / r))
  have hcancel (i) : a i ^ (-(q.toReal / r)) * y i * a i ^ (q.toReal / r) =
      y i := by
    rw [Real.rpow_neg (ha i).le, mul_right_comm,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (ha i) (q.toReal / r)).ne', one_mul]
  simpa only [hcancel, abs_of_pos (Real.rpow_pos_of_pos (ha _) _),
    ← Real.rpow_mul (ha _).le, div_mul_cancel₀ _ hpqr.symm.ne_zero]
    using h.trans_eq (mul_comm _ _)

omit [Fact (1 ≤ p)] in
private lemma scalar_rescaling_norm {q : ℝ≥0∞} {r : ℝ}
    (hpqr : p.toReal.HolderTriple r q.toReal) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) :
    (∑ i, a i ^ q.toReal) ^ (1 / r) *
      ‖WithLp.toLp p (fun i ↦ a i ^ (-(q.toReal / r)) * a i)‖ =
        ‖WithLp.toLp q a‖ := by
  simp_rw [rescaling_mul hpqr (ha _)]
  rw [norm_toLp_rpow a (fun i ↦ (ha i).le) hpqr.pos,
    div_mul_cancel₀ _ hpqr.ne_zero]
  rw [← Real.rpow_add_of_nonneg
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i).le _) hpqr.symm.one_div_nonneg
      hpqr.one_div_nonneg, hpqr.symm.one_div_add_one_div]
  simp only [PiLp.norm_eq_sum hpqr.pos', Real.norm_of_nonneg (ha _).le]

private lemma scalar_rescaling_top_bound {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → ℝ) :
    ‖WithLp.toLp q y‖ ≤ ‖WithLp.toLp q a‖ *
      ‖WithLp.toLp ∞ (fun i ↦ (a i)⁻¹ * y i)‖ := by
  let M := ‖WithLp.toLp ∞ (fun i ↦ (a i)⁻¹ * y i)‖
  have hpoint (i) : |y i| ≤ M * a i := by
    have h := mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le (WithLp.toLp ∞ (fun i ↦ (a i)⁻¹ * y i)) i) (ha i).le
    simpa only [PiLp.toLp_apply, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos (ha i), ← mul_assoc, mul_inv_cancel₀ (ha i).ne', one_mul]
      using h.trans_eq (mul_comm _ _)
  have hnorm : ‖WithLp.toLp q y‖ ≤ ‖M • WithLp.toLp q a‖ := by
    apply norm_le_norm_of_abs_le_abs
    exact fun i ↦ (hpoint i).trans_eq
      (abs_of_nonneg (mul_nonneg (norm_nonneg _) (ha i).le)).symm
  simpa only [norm_smul, M, norm_norm, mul_comm] using hnorm

private lemma exists_scalar_rescaling {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hqp : q < p) {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ (w : Fin n → ℝ) (K : ℝ), (∀ i, 0 ≤ w i) ∧ 0 ≤ K ∧
      (∀ y : Fin n → ℝ,
        ‖WithLp.toLp q y‖ ≤ K * ‖WithLp.toLp p (fun i ↦ w i * y i)‖) ∧
      K * ‖WithLp.toLp p (fun i ↦ w i * a i)‖ ≤ ‖WithLp.toLp q a‖ := by
  by_cases hp : p = ∞
  · subst p
    refine ⟨fun i ↦ (a i)⁻¹, ‖WithLp.toLp q a‖,
      fun i ↦ inv_nonneg.mpr (ha i).le, norm_nonneg _,
      scalar_rescaling_top_bound a ha, ?_⟩
    apply (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_one _)
    simp [PiLp.norm_toLp, inv_mul_cancel₀ (ha _).ne',
      pi_norm_le_iff_of_nonneg zero_le_one]
  have hq : q ≠ ∞ := ne_of_lt (hqp.trans_le le_top)
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos
    (ne_of_gt (zero_lt_one.trans_le Fact.out)) hp
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos
    (ne_of_gt (zero_lt_one.trans_le Fact.out)) hq
  have hlt := (ENNReal.toReal_lt_toReal hq hp).mpr hqp
  let r := q.toReal * p.toReal / (p.toReal - q.toReal)
  have hr : 0 < r := div_pos (mul_pos hq0 hp0) (sub_pos.mpr hlt)
  have hh : p.toReal.HolderTriple r q.toReal := ⟨by
    dsimp [r]
    field_simp
    ring, hp0, hr⟩
  exact ⟨fun i ↦ a i ^ (-(q.toReal / r)), (∑ i, a i ^ q.toReal) ^ (1 / r),
    fun i ↦ Real.rpow_nonneg (ha i).le _,
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i).le _) _,
    scalar_rescaling_bound hh a ha, (scalar_rescaling_norm hh a ha).le⟩

private lemma norm_latticePSum_le_of_rescaling {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {C : ℝ} (hC : ConvexWith p C T) (hqp : q < p) {n : ℕ}
    (x : Fin n → E) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hxa : ∀ i, ‖x i‖ ≤ a i) :
    ‖latticePSum q (fun i ↦ T (x i))‖ ≤ C * ‖WithLp.toLp q a‖ := by
  obtain ⟨w, K, hw, hK, hscalar, hnorm⟩ := exists_scalar_rescaling hqp a ha
  have hinput : ‖WithLp.toLp p (fun i ↦ ‖w i • x i‖)‖ ≤
      ‖WithLp.toLp p (fun i ↦ w i * a i)‖ := by
    apply norm_le_norm_of_abs_le_abs
    change ∀ i, |‖w i • x i‖| ≤ |w i * a i|
    simpa only [norm_smul, Real.norm_of_nonneg (hw _), abs_mul,
      abs_of_nonneg (hw _), abs_norm, abs_of_pos (ha _)] using
      fun i ↦ mul_le_mul_of_nonneg_left (hxa i) (hw i)
  have hout : ‖latticePSum p (fun i ↦ w i • T (x i))‖ ≤
      C * ‖WithLp.toLp p (fun i ↦ w i * a i)‖ := by
    simpa only [map_smul] using (hC.2 n (fun i ↦ w i • x i)).trans
      (mul_le_mul_of_nonneg_left hinput hC.1)
  have hlattice := latticePSum_le_of_scalar_bound (fun i ↦ T (x i)) w K hscalar
  calc
    ‖latticePSum q (fun i ↦ T (x i))‖ ≤
        ‖K • latticePSum p (fun i ↦ w i • T (x i))‖ :=
      norm_le_norm_of_abs_le_abs ((abs_of_nonneg (latticePSum_nonneg q _)).trans_le
        (hlattice.trans (le_abs_self _)))
    _ = K * ‖latticePSum p (fun i ↦ w i • T (x i))‖ :=
      norm_smul_of_nonneg hK _
    _ ≤ K * (C * ‖WithLp.toLp p (fun i ↦ w i * a i)‖) :=
      mul_le_mul_of_nonneg_left hout hK
    _ = C * (K * ‖WithLp.toLp p (fun i ↦ w i * a i)‖) := mul_left_comm _ _ _
    _ ≤ C * ‖WithLp.toLp q a‖ := mul_le_mul_of_nonneg_left hnorm hC.1

/-- Decreasing the exponent preserves every admissible operator convexity constant.
The exponents may include infinity and satisfy `1 ≤ q ≤ p`. -/
theorem ConvexWith.of_le {q : ℝ≥0∞} [Fact (1 ≤ q)] {C : ℝ}
    (hC : ConvexWith p C T) (hqp : q ≤ p) : ConvexWith q C T := by
  rcases hqp.eq_or_lt with hqp | hqp
  · subst q
    exact hC
  refine ⟨hC.1, fun n x ↦ ?_⟩
  have hcont : Continuous (fun δ : ℝ ↦ C *
      ‖WithLp.toLp q (fun i ↦ ‖x i‖ + δ)‖) :=
    continuous_const.mul (continuous_norm.comp ((PiLp.continuous_toLp q _).comp
      (continuous_pi fun _ ↦ continuous_const.add continuous_id)))
  have hlim := (hcont.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact norm_latticePSum_le_of_rescaling hC hqp x (fun i ↦ ‖x i‖ + δ)
    (fun i ↦ add_pos_of_nonneg_of_pos (norm_nonneg _) hδ)
    (fun _ ↦ le_add_of_nonneg_right hδ.le)

/-- A p-convex operator is q-convex whenever `1 ≤ q ≤ p`.
This also applies when the original exponent is infinity. -/
theorem IsPConvexOp.of_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hT : IsPConvexOp p T) (hqp : q ≤ p) : IsPConvexOp q T :=
  hT.elim fun C hC ↦ ⟨C, hC.of_le hqp⟩

/-- A p-convex Banach lattice is q-convex whenever `1 ≤ q ≤ p`.
The result follows by applying exponent monotonicity to the identity operator. -/
theorem IsPConvex.of_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hX : IsPConvex p X) (hqp : q ≤ p) : IsPConvex q X :=
  IsPConvexOp.of_le hX hqp
