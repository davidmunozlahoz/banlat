/-
Authors: Pedro Tradacete
-/

import BanLat.QConcavity.Basic
import BanLat.LocallySolid.LatticeSeminormQuotient
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Factorization of q-concave operators

The lattice seminorm associated to a q-concave operator yields an intermediate q-concave
Banach lattice through which the operator factors.
-/

open scoped ENNReal Topology

noncomputable section

universe u v

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]
variable {X : Type u} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]

/-- For nonnegative `u` and `v` with `0 < u + v`, a family whose lattice q-sum is bounded
by `u + v` splits into families whose lattice q-sums are bounded respectively by `u` and `v`. -/
private lemma exists_latticePSum_split_of_pos {n : ℕ} (x : Fin n → X) {u v : X}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : latticePSum q x ≤ u + v) (hw : 0 < u + v) :
    ∃ a b : Fin n → X, (∀ i, a i + b i = x i) ∧
      latticePSum q a ≤ u ∧ latticePSum q b ≤ v := by
  classical
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  let := OrderIdeal.principalNormedAddCommGroup (u + v)
  let : Lattice ↥(OrderIdeal.principal (u + v)) := OrderIdeal.instLatticePrincipal (u + v)
  let : IsOrderedAddMonoid ↥(OrderIdeal.principal (u + v)) :=
    OrderIdeal.instIsOrderedAddMonoidPrincipal (u + v)
  let := OrderIdeal.principalAMSpaceWithUnit hw.le
    (IsUniformlyCompleteVectorLattice.complete_principal (u + v) hw)
  have : Nontrivial ↥(OrderIdeal.principal (u + v)) :=
    ⟨⟨⟨u + v, OrderIdeal.self_mem_principal (u + v)⟩, 0,
      fun hzero ↦ hw.ne' (congrArg Subtype.val hzero)⟩⟩
  let x' : Fin n → ↥(OrderIdeal.principal (u + v)) := fun i ↦
    ⟨x i, (OrderIdeal.principal (u + v)).mem_of_abs_le_abs
      (OrderIdeal.self_mem_principal _) (((abs_le_latticePSum q x i).trans h).trans
        (le_abs_self _))⟩
  let u' : ↥(OrderIdeal.principal (u + v)) :=
    ⟨u, (OrderIdeal.principal (u + v)).solid (OrderIdeal.self_mem_principal _) hu
      (le_add_of_nonneg_right hv)⟩
  let v' : ↥(OrderIdeal.principal (u + v)) :=
    ⟨v, (OrderIdeal.principal (u + v)).solid (OrderIdeal.self_mem_principal _) hv
      (le_add_of_nonneg_left hu)⟩
  let K := AMSpaceWithUnit.kakutaniEquiv ↥(OrderIdeal.principal (u + v))
  let B := (OrderIdeal.principal (u + v)).subtype.comp K.symm.toVecLatEquiv.toVecLatHom
  let f := fun i ↦ K (x' i)
  have hKu : 0 ≤ K u' := K.toVecLatEquiv.toVecLatHom.map_nonneg (show 0 ≤ u' from hu)
  have hKv : 0 ≤ K v' := K.toVecLatEquiv.toVecLatHom.map_nonneg (show 0 ≤ v' from hv)
  have hunit : K u' + K v' = 1 :=
    (map_add K.toLinearIsometryEquiv u' v').symm.trans
      (AMSpaceWithUnit.kakutaniEquiv_unit _)
  have hfamily : latticePSum q x' ≤ u' + v' :=
    (latticePSum_map q (OrderIdeal.principal (u + v)).subtype x').trans_le h
  have hSf : latticePSum q f ≤ 1 :=
    (latticePSum_map q K.toVecLatEquiv.toVecLatHom x').symm.trans_le
      ((K.toOrderIso.monotone hfamily).trans_eq (AMSpaceWithUnit.kakutaniEquiv_unit _))
  have hBK (z : ↥(OrderIdeal.principal (u + v))) : B (K z) = (z : X) :=
    congrArg Subtype.val (K.toLinearIsometryEquiv.symm_apply_apply z)
  have hfu : latticePSum q (fun i ↦ f i * K u') ≤ K u' :=
    (latticePSum_mul_continuousMap q f (K u')).trans_le (fun k ↦
      (mul_le_mul_of_nonneg_right (hSf k) (abs_nonneg _)).trans_eq
        ((one_mul _).trans (abs_of_nonneg (hKu k))))
  have hfv : latticePSum q (fun i ↦ f i * K v') ≤ K v' :=
    (latticePSum_mul_continuousMap q f (K v')).trans_le (fun k ↦
      (mul_le_mul_of_nonneg_right (hSf k) (abs_nonneg _)).trans_eq
        ((one_mul _).trans (abs_of_nonneg (hKv k))))
  refine ⟨fun i ↦ B (f i * K u'), fun i ↦ B (f i * K v'), ?_,
    (latticePSum_map q B _).symm.trans_le ((B.monotone hfu).trans_eq (hBK u')),
    (latticePSum_map q B _).symm.trans_le ((B.monotone hfv).trans_eq (hBK v'))⟩
  intro i
  rw [← map_add, ← mul_add, hunit, mul_one]
  exact hBK (x' i)

/-- For nonnegative `u` and `v`, a family whose lattice q-sum is bounded
by `u + v` splits into families whose lattice q-sums are bounded respectively by `u` and `v`. -/
private lemma exists_latticePSum_split {n : ℕ} (x : Fin n → X) {u v : X}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : latticePSum q x ≤ u + v) :
    ∃ a b : Fin n → X, (∀ i, a i + b i = x i) ∧
      latticePSum q a ≤ u ∧ latticePSum q b ≤ v := by
  by_cases hw : u + v = 0
  · exact ⟨x, fun _ ↦ 0, fun _ ↦ add_zero _, (h.trans_eq hw).trans hu,
      (latticePSum_zero q).trans_le hv⟩
  · exact exists_latticePSum_split_of_pos x hu hv h
      (lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm hw))

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar q-norms of operator images of families whose lattice q-sum is dominated by `|x|`. -/
private def factorizationValues (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : X →L[ℝ] E) (x : X) : Set ℝ :=
  {r | ∃ (n : ℕ) (y : Fin n → X), latticePSum q y ≤ |x| ∧
    ‖WithLp.toLp q (fun i ↦ ‖T (y i)‖)‖ = r}

/-- The supremum over scalar q-norms of operator images of families whose lattice q-sum is
dominated by `|x|`, this defines the candidate factorization seminorm. -/
private def factorizationSeminormValue (q : ℝ≥0∞) [Fact (1 ≤ q)] (T : X →L[ℝ] E) (x : X) : ℝ :=
  sSup (factorizationValues q T x)

/-- Concavity bounds all scalar q-norms of operator images of families whose lattice q-sum is
dominated by `|x|` by the original norm. -/
private lemma factorizationValues_bddAbove {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) (x : X) : BddAbove (factorizationValues q T x) :=
  ⟨C * ‖x‖, fun _ ⟨n, y, hy, hr⟩ ↦ hr ▸ (hT.2 n y).trans
    (mul_le_mul_of_nonneg_left (norm_le_norm_of_abs_le_abs
      ((abs_of_nonneg (latticePSum_nonneg q y)).trans_le hy)) hT.1)⟩

/-- Zero is admissible as a scalar q-norm of an operator image of a family whose lattice q-sum is
dominated by `|x|` for every vector `x`. -/
private lemma zero_mem_factorizationValues (T : X →L[ℝ] E) (x : X) :
    0 ∈ factorizationValues q T x :=
  ⟨0, fun _ ↦ 0, (latticePSum_zero q).trans_le (abs_nonneg x), by simp [Pi.zero_def]⟩

/-- Every scalar q-norm of an operator image of a family whose lattice q-sum is dominated by `|x|`
is bounded by the factorization seminorm. -/
private lemma le_factorizationSeminormValue {T : X →L[ℝ] E} {C : ℝ} (hT : ConcaveWith q C T)
    {x : X} {n : ℕ} (y : Fin n → X) (hy : latticePSum q y ≤ |x|) :
    ‖WithLp.toLp q (fun i ↦ ‖T (y i)‖)‖ ≤ factorizationSeminormValue q T x :=
  le_csSup (factorizationValues_bddAbove hT x) ⟨n, y, hy, rfl⟩

/-- The factorization seminorm is nonnegative. -/
private lemma factorizationSeminormValue_nonneg {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) (x : X) : 0 ≤ factorizationSeminormValue q T x :=
  le_csSup (factorizationValues_bddAbove hT x) (zero_mem_factorizationValues T x)

/-- The concavity constant of the operator `T` bounds the factorization seminorm by the original
norm. -/
private lemma factorizationSeminormValue_le {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) (x : X) : factorizationSeminormValue q T x ≤ C * ‖x‖ :=
  csSup_le ⟨0, zero_mem_factorizationValues T x⟩ (fun _ ⟨n, y, hy, hr⟩ ↦
    hr ▸ (hT.2 n y).trans (mul_le_mul_of_nonneg_left (norm_le_norm_of_abs_le_abs
      ((abs_of_nonneg (latticePSum_nonneg q y)).trans_le hy)) hT.1))

/-- Domination of absolute values implies domination of factorization seminorms. -/
private lemma factorizationSeminormValue_mono {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) {x y : X} (hxy : |x| ≤ |y|) :
    factorizationSeminormValue q T x ≤ factorizationSeminormValue q T y :=
  csSup_le_csSup (factorizationValues_bddAbove hT y) ⟨0, zero_mem_factorizationValues T x⟩
    (fun _ ⟨n, z, hz, hr⟩ ↦ ⟨n, z, hz.trans hxy, hr⟩)

/-- A singleton family shows that the factorization seminorm dominates the norm of the operator
image. -/
private lemma norm_apply_le_factorizationSeminormValue {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) (x : X) : ‖T x‖ ≤ factorizationSeminormValue q T x := by
  simpa only [PiLp.toLp_apply, norm_norm] using
    (PiLp.norm_apply_le (WithLp.toLp q (fun _ : Fin 1 ↦ ‖T x‖)) 0).trans
      (le_factorizationSeminormValue hT (x := x) (fun _ : Fin 1 ↦ x) (by simp))

/-- The scalar q-norm of the image norms satisfies the triangle inequality for families. -/
private lemma imageFamilyNorm_add_le (T : X →L[ℝ] E) {n : ℕ} (a b : Fin n → X) :
    ‖WithLp.toLp q (fun i ↦ ‖T (a i + b i)‖)‖ ≤
      ‖WithLp.toLp q (fun i ↦ ‖T (a i)‖)‖ + ‖WithLp.toLp q (fun i ↦ ‖T (b i)‖)‖ := by
  simpa only [PiLp.norm_toLp_norm, map_add, ← WithLp.toLp_add, Pi.add_def] using
    norm_add_le (WithLp.toLp q (fun i ↦ T (a i))) (WithLp.toLp q (fun i ↦ T (b i)))

/-- The triangle inequality for the factorization seminorm. -/
private lemma factorizationSeminormValue_add_le {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) (x z : X) :
    factorizationSeminormValue q T (x + z) ≤
      factorizationSeminormValue q T x + factorizationSeminormValue q T z := by
  apply csSup_le ⟨0, zero_mem_factorizationValues T (x + z)⟩
  rintro _ ⟨n, y, hy, rfl⟩
  obtain ⟨a, b, hab, ha, hb⟩ := exists_latticePSum_split y (abs_nonneg x) (abs_nonneg z)
    (hy.trans (abs_add_le x z))
  simpa only [hab] using (imageFamilyNorm_add_le T a b).trans
    (add_le_add (le_factorizationSeminormValue hT a ha) (le_factorizationSeminormValue hT b hb))

/-- The factorization seminorm vanishes at zero. -/
private lemma factorizationSeminormValue_zero {T : X →L[ℝ] E} {C : ℝ} (hT : ConcaveWith q C T) :
    factorizationSeminormValue q T 0 = 0 :=
  le_antisymm (by simpa only [norm_zero, mul_zero] using factorizationSeminormValue_le hT 0)
    (factorizationSeminormValue_nonneg hT 0)

/-- Scaling a family scales the scalar q-norm of its image norms by the absolute value of the
scalar. -/
private lemma imageFamilyNorm_smul (T : X →L[ℝ] E) {n : ℕ} (a : Fin n → X) (r : ℝ) :
    ‖WithLp.toLp q (fun i ↦ ‖T (r • a i)‖)‖ =
      |r| * ‖WithLp.toLp q (fun i ↦ ‖T (a i)‖)‖ := by
  simpa only [PiLp.norm_toLp_norm, map_smul, ← WithLp.toLp_smul, Pi.smul_def,
    Real.norm_eq_abs] using norm_smul r (WithLp.toLp q (fun i ↦ T (a i)))

/-- Rescaling admissible families bounds the seminorm of a nonzero scalar multiple. -/
private lemma factorizationSeminormValue_smul_le_of_ne_zero {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) (x : X) {r : ℝ} (hr : r ≠ 0) :
    factorizationSeminormValue q T (r • x) ≤ |r| * factorizationSeminormValue q T x := by
  apply csSup_le ⟨0, zero_mem_factorizationValues T (r • x)⟩
  rintro _ ⟨n, y, hy, rfl⟩
  have hy' : latticePSum q (fun i ↦ r⁻¹ • y i) ≤ |x| := by
    simpa only [latticePSum_smul, abs_smul', smul_smul, ← abs_mul,
      inv_mul_cancel₀ hr, abs_one, one_smul] using
      smul_le_smul_of_nonneg_left hy (abs_nonneg r⁻¹)
  have hout : ‖WithLp.toLp q (fun i ↦ ‖T (y i)‖)‖ =
      |r| * ‖WithLp.toLp q (fun i ↦ ‖T (r⁻¹ • y i)‖)‖ := by
    simpa only [smul_smul, mul_inv_cancel₀ hr, one_smul] using
      imageFamilyNorm_smul (q := q) T (fun i ↦ r⁻¹ • y i) r
  exact hout.trans_le (mul_le_mul_of_nonneg_left
    (le_factorizationSeminormValue hT (fun i ↦ r⁻¹ • y i) hy') (abs_nonneg r))

/-- The candidate factorization seminorm satisfies the scalar norm bound. -/
private lemma factorizationSeminormValue_smul_le {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) (r : ℝ) (x : X) :
    factorizationSeminormValue q T (r • x) ≤ ‖r‖ * factorizationSeminormValue q T x := by
  by_cases hr : r = 0
  · simp only [hr, zero_smul, factorizationSeminormValue_zero hT, norm_zero, zero_mul, le_refl]
  · simpa only [Real.norm_eq_abs] using factorizationSeminormValue_smul_le_of_ne_zero hT x hr

/-- The supremum over dominated families is a lattice seminorm for a q-concave operator. -/
private def factorizationSeminorm {T : X →L[ℝ] E} {C : ℝ} (hT : ConcaveWith q C T) :
    LatticeSeminorm X where
  toSeminorm := Seminorm.ofSMulLE (factorizationSeminormValue q T)
    (factorizationSeminormValue_zero hT)
    (factorizationSeminormValue_add_le hT) (factorizationSeminormValue_smul_le hT)
  monotone_abs' := factorizationSeminormValue_mono hT

/-- Dominated finite families approximate the factorization seminorm from below. -/
private lemma exists_family_factorizationSeminormValue_lt (T : X →L[ℝ] E) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (y : Fin n → X), latticePSum q y ≤ |x| ∧
      factorizationSeminormValue q T x < ‖WithLp.toLp q (fun i ↦ ‖T (y i)‖)‖ + ε := by
  obtain ⟨r, ⟨n, y, hy, hr⟩, h⟩ := exists_lt_of_lt_csSup
    ⟨0, zero_mem_factorizationValues (q := q) T x⟩
    (sub_lt_self (factorizationSeminormValue q T x) hε)
  exact ⟨n, y, hy, sub_lt_iff_lt_add.mp (h.trans_eq hr.symm)⟩

/-- Families dominated separately by `|x_i|` can be combined into one family admissible for the
seminorm at `latticePSum q x`. -/
private lemma nested_imageFamilyNorm_le {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) {n : ℕ} (x : Fin n → X) (k : Fin n → ℕ)
    (y : ∀ i, Fin (k i) → X) (hy : ∀ i, latticePSum q (y i) ≤ |x i|) :
    ‖WithLp.toLp q (fun i ↦ ‖WithLp.toLp q (fun j ↦ ‖T (y i j)‖)‖)‖ ≤
      factorizationSeminormValue q T (latticePSum q x) := by
  classical
  let e := Fintype.equivFin (Σ i, Fin (k i))
  let z : Fin (Fintype.card (Σ i, Fin (k i))) → X := fun j ↦ y (e.symm j).1 (e.symm j).2
  have hz (i : Fin n) (j : Fin (k i)) : z (e ⟨i, j⟩) = y i j :=
    congrArg (fun a : Σ i, Fin (k i) ↦ y a.1 a.2) (e.symm_apply_apply ⟨i, j⟩)
  have hrows : latticePSum q (fun i ↦ latticePSum q (y i)) ≤ |latticePSum q x| :=
    ((latticePSum_mono q (fun i ↦ latticePSum q (y i)) (fun i ↦ |x i|)
      (fun i ↦ ((abs_of_nonneg (latticePSum_nonneg q (y i))).trans_le (hy i)).trans_eq
        (abs_abs (x i)).symm)).trans_eq (latticePSum_abs q x)).trans (le_abs_self _)
  have hdom : latticePSum q z ≤ |latticePSum q x| := by
    simpa only [← latticePSum_sigma q e z, hz] using hrows
  have hnorm : ‖WithLp.toLp q (fun i ↦ ‖WithLp.toLp q (fun j ↦ ‖T (y i j)‖)‖)‖ =
      ‖WithLp.toLp q (fun j ↦ ‖T (z j)‖)‖ := by
    simpa only [latticePSum_real, hz] using latticePSum_sigma q e (fun j ↦ ‖T (z j)‖)
  exact hnorm.trans_le (le_factorizationSeminormValue hT z hdom)

/-- The factorization seminorm satisfies q-concavity with constant one. -/
private lemma factorizationSeminormValue_latticePSum {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) {n : ℕ} (x : Fin n → X) :
    ‖WithLp.toLp q (fun i ↦ factorizationSeminormValue q T (x i))‖ ≤
      factorizationSeminormValue q T (latticePSum q x) := by
  have hcont : Continuous (fun δ : ℝ ↦ factorizationSeminormValue q T (latticePSum q x) +
      ‖WithLp.toLp q (fun _ : Fin n ↦ δ)‖) :=
    continuous_const.add (continuous_norm.comp ((PiLp.continuous_toLp q _).comp
      (continuous_pi fun _ ↦ continuous_id)))
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [show (fun _ : Fin n ↦ (0 : ℝ)) = 0 from rfl, WithLp.toLp_zero,
    norm_zero, add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  choose k y hy happ using fun i ↦ exists_family_factorizationSeminormValue_lt (q := q) T (x i) hδ
  let a : Fin n → ℝ := fun i ↦ ‖WithLp.toLp q (fun j ↦ ‖T (y i j)‖)‖
  have hnorm : ‖WithLp.toLp q (fun i ↦ factorizationSeminormValue q T (x i))‖ ≤
      ‖WithLp.toLp q (fun i ↦ a i + δ)‖ :=
    norm_le_norm_of_abs_le_abs (fun i ↦
      (abs_of_nonneg (factorizationSeminormValue_nonneg hT (x i))).trans_le
        ((happ i).le.trans (le_abs_self _)))
  exact (hnorm.trans (norm_add_le (WithLp.toLp q a) (WithLp.toLp q (fun _ : Fin n ↦ δ)))).trans
    (add_le_add (nested_imageFamilyNorm_le hT x k y hy) le_rfl)

/-- Completion of the quotient induced by the factorization seminorm gives a q-concave Banach
lattice with constant one. -/
private lemma factorizationSpace_concaveWith {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) :
    IsQConcaveWith q 1 (UniformSpace.Completion (factorizationSeminorm hT).Quotient) := by
  refine ⟨zero_le_one, fun n x ↦ ?_⟩
  simp only [ContinuousLinearMap.id_apply, one_mul]
  refine (DenseRange.piMap (fun _ : Fin n ↦
    (factorizationSeminorm hT).denseRange_toCompletion)).induction_on x ?_ ?_
  · exact isClosed_le
      (continuous_norm.comp ((PiLp.continuous_toLp q _).comp
        (continuous_pi fun i ↦ (continuous_apply i).norm)))
      (continuous_latticePSum q).norm
  · intro y
    change ‖WithLp.toLp q (fun i ↦ ‖(factorizationSeminorm hT).toCompletion (y i)‖)‖ ≤
      ‖latticePSum q (fun i ↦ (factorizationSeminorm hT).toCompletion (y i))‖
    simp only [← latticePSum_map q (factorizationSeminorm hT).toCompletion y,
      LatticeSeminorm.norm_toCompletion]
    exact factorizationSeminormValue_latticePSum hT y

/-- The canonical map into the completion of the quotient induced by the factorization seminorm. -/
private def factorizationMap {T : X →L[ℝ] E} {C : ℝ} (hT : ConcaveWith q C T) :
    X →L[ℝ] UniformSpace.Completion (factorizationSeminorm hT).Quotient :=
  (factorizationSeminorm hT).toCompletion.toLinearMap.mkContinuous C
    (fun x ↦ ((factorizationSeminorm hT).norm_toCompletion x).trans_le
      (factorizationSeminormValue_le hT x))

/-- The operator extends contractively across the canonical map into the factorization space. -/
private lemma exists_factorization_maps [CompleteSpace E] {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) :
    ∃ (R : X →L[ℝ] UniformSpace.Completion (factorizationSeminorm hT).Quotient)
      (S : UniformSpace.Completion (factorizationSeminorm hT).Quotient →L[ℝ] E),
      IsVecLatHom R ∧ DenseRange R ∧ ‖R‖ ≤ C ∧ ‖S‖ ≤ 1 ∧ S.comp R = T := by
  let R := factorizationMap hT
  let S := T.toLinearMap.extendOfNorm R.toLinearMap
  have hdense : DenseRange R := (factorizationSeminorm hT).denseRange_toCompletion
  have hRnorm : ‖R‖ ≤ C := R.opNorm_le_bound hT.1 (fun x ↦
    ((factorizationSeminorm hT).norm_toCompletion x).trans_le (factorizationSeminormValue_le hT x))
  have hbound (x : X) : ‖T.toLinearMap x‖ ≤ 1 * ‖R.toLinearMap x‖ :=
    (norm_apply_le_factorizationSeminormValue hT x).trans_eq
      (((factorizationSeminorm hT).norm_toCompletion x).symm.trans (one_mul _).symm)
  refine ⟨R, S, (factorizationSeminorm hT).toCompletion.isVecLatHom, hdense, hRnorm,
    LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hbound, ?_⟩
  ext x
  exact LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ x

/-- A q-concave operator with constant `C` factors through a Banach lattice with q-concavity
constant one. The first factor is a lattice homomorphism with dense range and norm at most `C`;
the second factor is contractive. -/
theorem ConcaveWith.exists_factorization [CompleteSpace E] {T : X →L[ℝ] E} {C : ℝ}
    (hT : ConcaveWith q C T) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : Lattice V)
      (_ : IsOrderedAddMonoid V) (_ : BanachLattice V),
      IsQConcaveWith q 1 V ∧ ∃ (R : X →L[ℝ] V) (S : V →L[ℝ] E),
        IsVecLatHom R ∧ DenseRange R ∧ ‖R‖ ≤ C ∧ ‖S‖ ≤ 1 ∧ S.comp R = T :=
  ⟨UniformSpace.Completion (factorizationSeminorm hT).Quotient,
    inferInstance, inferInstance, inferInstance, inferInstance,
    factorizationSpace_concaveWith hT, exists_factorization_maps hT⟩

/-- Every q-concave operator factors through a q-concave Banach lattice with constant one,
with a contractive second factor and the optimal bound on the norm of the first factor. -/
theorem IsQConcaveOp.exists_factorization [CompleteSpace E] {T : X →L[ℝ] E}
    (hT : IsQConcaveOp q T) :
    ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : Lattice V)
      (_ : IsOrderedAddMonoid V) (_ : BanachLattice V),
      IsQConcaveWith q 1 V ∧ ∃ (R : X →L[ℝ] V) (S : V →L[ℝ] E),
        IsVecLatHom R ∧ DenseRange R ∧ ‖R‖ ≤ concavityConstant q T ∧ ‖S‖ ≤ 1 ∧ S.comp R = T :=
  hT.concavityConstant_spec.exists_factorization
