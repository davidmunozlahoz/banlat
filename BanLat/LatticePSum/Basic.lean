/-
Authors: Pedro Tradacete
-/

import BanLat.Examples.CofK.FunctionalCalculus
import BanLat.Pi

/-!
# Finite lattice p-sums

For `1 ≤ p ≤ ∞`, homogeneous functional calculus defines the lattice p-sum of a finite
family in a Banach lattice. Lattice p-sums are nonnegative, dominate each absolute value,
and are preserved by vector lattice homomorphisms and by taking absolute values.
-/

open scoped ENNReal Topology

noncomputable section

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The finite ℓᵖ norm as a continuous positively homogeneous function.
At `p = ∞` this is the maximum of the absolute values, with empty value zero. -/
def pSumFunction (n : ℕ) : posHomFunctions n :=
  ⟨⟨fun a ↦ ‖WithLp.toLp p a‖,
    continuous_norm.comp (PiLp.continuous_toLp p (fun _ : Fin n ↦ ℝ))⟩,
    fun c hc a ↦ (norm_smul c (WithLp.toLp p a)).trans
      (congrArg (· * ‖WithLp.toLp p a‖) (Real.norm_of_nonneg hc))⟩

/-- Evaluation of the homogeneous p-sum function is the finite ℓᵖ norm. -/
@[simp]
theorem pSumFunction_apply {n : ℕ} (a : Fin n → ℝ) :
    pSumFunction p n a = ‖WithLp.toLp p a‖ := rfl

variable {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]

/-- The lattice p-sum of a finite family, defined by homogeneous functional calculus.
For finite `p` it represents $(\sum_i |x_i|^p)^{1/p}$. -/
def latticePSum {n : ℕ} (x : Fin n → X) : X :=
  letI := isUniformlyCompleteVectorLattice_of_banachLattice X
  PosHomFunction.functionalCalculus x (pSumFunction p n)

/-- Every finite lattice p-sum is nonnegative. -/
theorem latticePSum_nonneg {n : ℕ} (x : Fin n → X) :
    0 ≤ latticePSum p x :=
  letI := isUniformlyCompleteVectorLattice_of_banachLattice X
  (PosHomFunction.functionalCalculus x).map_nonneg (fun a ↦ norm_nonneg (WithLp.toLp p a))

/-- The lattice p-sum of a zero family is zero. -/
@[simp]
theorem latticePSum_zero {n : ℕ} :
    latticePSum p (fun _ : Fin n ↦ (0 : X)) = 0 :=
  letI := isUniformlyCompleteVectorLattice_of_banachLattice X
  PosHomFunction.functionalCalculus_zero (pSumFunction p n)

/-- The lattice p-sum of the empty family is zero. -/
@[simp]
theorem latticePSum_fin_zero (x : Fin 0 → X) :
    latticePSum p x = 0 :=
  (congrArg (latticePSum p) (Subsingleton.elim x (fun _ ↦ 0))).trans (latticePSum_zero p)

/-- Each absolute value in a finite family is bounded by its lattice p-sum. -/
theorem abs_le_latticePSum {n : ℕ} (x : Fin n → X) (i : Fin n) :
    |x i| ≤ latticePSum p x := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  have h : |PosHomFunction.coordinate i| ≤ pSumFunction p n :=
    fun a ↦ PiLp.norm_apply_le (WithLp.toLp p a) i
  simpa only [latticePSum, VecLatHom.map_abs, PosHomFunction.functionalCalculus_coordinate]
    using (PosHomFunction.functionalCalculus x).monotone h

/-- The lattice p-sum of a singleton is its absolute value. -/
@[simp]
theorem latticePSum_fin_one (x : Fin 1 → X) :
    latticePSum p x = |x 0| := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  have h : pSumFunction p 1 = |PosHomFunction.coordinate 0| := by
    ext a
    change ‖WithLp.toLp p a‖ = |a 0|
    have ha : a = Function.const (Fin 1) (a 0) :=
      funext fun i ↦ congrArg a (Subsingleton.elim i 0)
    rw [ha, PiLp.norm_toLp_const']
    simp [Real.norm_eq_abs]
  simp only [latticePSum, h, VecLatHom.map_abs,
    PosHomFunction.functionalCalculus_coordinate]

/-- At exponent one, the lattice p-sum is the sum of the absolute values. -/
@[simp]
theorem latticePSum_one {n : ℕ} (x : Fin n → X) :
    latticePSum 1 x = ∑ i, |x i| := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  have h : pSumFunction 1 n = ∑ i, |PosHomFunction.coordinate i| := by
    ext a
    simp [pSumFunction, PiLp.norm_eq_of_L1, Real.norm_eq_abs]
    rfl
  simp only [latticePSum, h, map_sum, VecLatHom.map_abs,
    PosHomFunction.functionalCalculus_coordinate]

/-- Vector lattice homomorphisms between Banach lattices preserve finite lattice p-sums. -/
theorem latticePSum_map {Y : Type*} [NormedAddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [BanachLattice Y] (T : VecLatHom X Y)
    {n : ℕ} (x : Fin n → X) :
    T (latticePSum p x) = latticePSum p (fun i ↦ T (x i)) :=
  letI := isUniformlyCompleteVectorLattice_of_banachLattice X
  letI := isUniformlyCompleteVectorLattice_of_banachLattice Y
  PosHomFunction.functionalCalculus_map T x (pSumFunction p n)

/-- Taking absolute values of all entries leaves a finite lattice p-sum unchanged. -/
@[simp]
theorem latticePSum_abs {n : ℕ} (x : Fin n → X) :
    latticePSum p (fun i ↦ |x i|) = latticePSum p x := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  have h : PosHomFunction.comp (pSumFunction p n)
      (fun i ↦ |PosHomFunction.coordinate i|) = pSumFunction p n := by
    ext a
    exact norm_abs_eq_norm (WithLp.toLp p a)
  simpa only [VecLatHom.map_abs, PosHomFunction.functionalCalculus_coordinate, h,
    latticePSum] using PosHomFunction.functionalCalculus_comp x
      (fun i ↦ |PosHomFunction.coordinate i|) (pSumFunction p n)

/-- The lattice p-sum of real scalars is their scalar p-norm. -/
@[simp]
theorem latticePSum_real {n : ℕ} (x : Fin n → ℝ) :
    latticePSum p x = ‖WithLp.toLp p x‖ :=
  letI := isUniformlyCompleteVectorLattice_of_banachLattice ℝ
  PosHomFunction.functionalCalculus_real x (pSumFunction p n)

/-- A lattice p-sum of continuous functions is computed pointwise as a scalar p-norm. -/
@[simp]
theorem latticePSum_continuousMap_apply {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {n : ℕ} (f : Fin n → C(K, ℝ)) (k : K) :
    (latticePSum p f) k = ‖WithLp.toLp p (fun i ↦ f i k)‖ :=
  PosHomFunction.functionalCalculus_continuousMap_apply f (pSumFunction p n) k

/-- Multiplying every function in a finite family by u multiplies its lattice p-sum by |u|:
latticePSum p (fun i ↦ f i * u) = latticePSum p f * |u|. -/
theorem latticePSum_mul_continuousMap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {n : ℕ} (f : Fin n → C(K, ℝ)) (u : C(K, ℝ)) :
    latticePSum p (fun i ↦ f i * u) = latticePSum p f * |u| := by
  ext k
  simpa only [latticePSum_continuousMap_apply, ContinuousMap.mul_apply,
    ContinuousMap.abs_apply, ← WithLp.toLp_smul, Pi.smul_def, smul_eq_mul,
    Real.norm_eq_abs, mul_comm] using norm_smul (u k) (WithLp.toLp p (fun i ↦ f i k))

/-- Scaling all coordinates scales the scalar p-norm function by the absolute value of the
scalar. -/
private lemma pSumFunction_comp_smul (r : ℝ) (n : ℕ) :
    PosHomFunction.comp (pSumFunction p n) (fun i ↦ r • PosHomFunction.coordinate i) =
      |r| • pSumFunction p n := by
  ext a
  change ‖WithLp.toLp p (r • a)‖ = |r| * ‖WithLp.toLp p a‖
  simp only [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- Scaling every vector scales its lattice p-sum by the absolute value of the scalar. -/
theorem latticePSum_smul {n : ℕ} (r : ℝ) (x : Fin n → X) :
    latticePSum p (fun i ↦ r • x i) = |r| • latticePSum p x := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  simpa only [map_smul, ← PosHomFunction.functionalCalculus_comp,
    PosHomFunction.functionalCalculus_coordinate, latticePSum] using
    congrArg (PosHomFunction.functionalCalculus x) (pSumFunction_comp_smul p r n)

/-- Grouping a finite scalar family into rows, taking each row’s `$\ell_p$`-norm, and then taking
the `$\ell_p$`-norm of those results preserves the original `$\ell_p$`-norm. -/
private lemma norm_nested_toLp {n m : ℕ} {k : Fin n → ℕ}
    (e : (Σ i, Fin (k i)) ≃ Fin m) (a : Fin m → ℝ) :
    ‖WithLp.toLp p (fun i ↦ ‖WithLp.toLp p (fun j ↦ a (e ⟨i, j⟩))‖)‖ =
      ‖WithLp.toLp p a‖ :=
  (PiLp.norm_toLp_norm p _).trans
    (((LinearIsometryEquiv.piLpCurry ℝ p (fun i (_ : Fin (k i)) ↦ ℝ)).norm_map
      (WithLp.toLp p (fun z : Σ i, Fin (k i) ↦ a (e z)))).trans
      ((LinearIsometryEquiv.piLpCongrLeft p ℝ ℝ e.symm).norm_map (WithLp.toLp p a)))

/-- Composing p-norm functions along a finite partition gives the original p-norm function. -/
private lemma pSumFunction_comp_sigma {n m : ℕ} {k : Fin n → ℕ}
    (e : (Σ i, Fin (k i)) ≃ Fin m) :
    PosHomFunction.comp (pSumFunction p n) (fun i ↦
      PosHomFunction.comp (pSumFunction p (k i)) (fun j ↦ PosHomFunction.coordinate (e ⟨i, j⟩))) =
        pSumFunction p m := by
  ext a
  exact norm_nested_toLp p e a

/-- Regrouping a finite family into rows preserves its iterated lattice p-sum. -/
theorem latticePSum_sigma {n m : ℕ} {k : Fin n → ℕ}
    (e : (Σ i, Fin (k i)) ≃ Fin m) (x : Fin m → X) :
    latticePSum p (fun i ↦ latticePSum p (fun j ↦ x (e ⟨i, j⟩))) = latticePSum p x := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  simpa only [← PosHomFunction.functionalCalculus_comp,
    PosHomFunction.functionalCalculus_coordinate, latticePSum] using
    congrArg (PosHomFunction.functionalCalculus x) (pSumFunction_comp_sigma p e)

/-- Coordinatewise truncation of absolute values does not increase a scalar p-norm. -/
private lemma pSumFunction_inf_abs_le (n : ℕ) :
    PosHomFunction.comp (pSumFunction p n) (fun i ↦
      |PosHomFunction.coordinate (Fin.castAdd n i)| ⊓
        |PosHomFunction.coordinate (Fin.natAdd n i)|) ≤
      PosHomFunction.comp (pSumFunction p n) (fun i ↦
        PosHomFunction.coordinate (Fin.natAdd n i)) := by
  intro a
  change ‖WithLp.toLp p (fun i ↦ |a (Fin.castAdd n i)| ⊓ |a (Fin.natAdd n i)|)‖ ≤
    ‖WithLp.toLp p (fun i ↦ a (Fin.natAdd n i))‖
  exact norm_le_norm_of_abs_le_abs (fun i ↦
    (abs_of_nonneg (le_inf (abs_nonneg (a (Fin.castAdd n i)))
      (abs_nonneg (a (Fin.natAdd n i))))).trans_le inf_le_right)

/-- Coordinatewise domination of absolute values implies domination of lattice p-sums. -/
theorem latticePSum_mono {n : ℕ} (x y : Fin n → X) (h : ∀ i, |x i| ≤ |y i|) :
    latticePSum p x ≤ latticePSum p y := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  have hcalc : latticePSum p (fun i ↦ |x i| ⊓ |y i|) ≤ latticePSum p y := by
    simpa only [← PosHomFunction.functionalCalculus_comp, map_inf, VecLatHom.map_abs,
      PosHomFunction.functionalCalculus_coordinate, Fin.addCases_left, Fin.addCases_right,
      latticePSum] using
      (PosHomFunction.functionalCalculus (Fin.addCases x y)).monotone
        (pSumFunction_inf_abs_le p n)
  simpa only [inf_eq_left.mpr (h _), latticePSum_abs] using hcalc

/-- The scalar triangle inequality
`$\|a+b\|_{\ell_p} \le \|a\|_{\ell_p}+\|b\|_{\ell_p}$`, viewed as a pointwise inequality
between positively homogeneous functions. -/
private lemma pSumFunction_add_le (n : ℕ) :
    PosHomFunction.comp (pSumFunction p n) (fun i ↦
      PosHomFunction.coordinate (Fin.castAdd n i) + PosHomFunction.coordinate (Fin.natAdd n i)) ≤
      PosHomFunction.comp (pSumFunction p n) (fun i ↦
        PosHomFunction.coordinate (Fin.castAdd n i)) +
      PosHomFunction.comp (pSumFunction p n) (fun i ↦
        PosHomFunction.coordinate (Fin.natAdd n i)) :=
  fun a ↦ norm_add_le (WithLp.toLp p (fun i ↦ a (Fin.castAdd n i)))
    (WithLp.toLp p (fun i ↦ a (Fin.natAdd n i)))

/-- Finite lattice p-sums satisfy the triangle inequality in lattice order. -/
theorem latticePSum_add_le {n : ℕ} (x y : Fin n → X) :
    latticePSum p (fun i ↦ x i + y i) ≤ latticePSum p x + latticePSum p y := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  simpa only [← PosHomFunction.functionalCalculus_comp, map_add,
    PosHomFunction.functionalCalculus_coordinate, Fin.addCases_left, Fin.addCases_right,
    latticePSum] using
    (PosHomFunction.functionalCalculus (Fin.addCases x y)).monotone (pSumFunction_add_le p n)

/-- A finite scalar p-norm is bounded by the sum of the absolute values of the coordinates. -/
private lemma norm_toLp_le_sum_abs {n : ℕ} (a : Fin n → ℝ) :
    ‖WithLp.toLp p a‖ ≤ ∑ i, |a i| := by
  have hsum : ∑ i, PiLp.single p i (a i) = WithLp.toLp p a := by
    simpa only [WithLp.toLp_sum, PiLp.toLp_single] using
      congrArg (WithLp.toLp p) (Finset.univ_sum_single a)
  simpa only [hsum, PiLp.norm_single, Real.norm_eq_abs] using
    norm_sum_le Finset.univ (fun i ↦ PiLp.single p i (a i))

/-- Every finite lattice p-sum is bounded by the sum of the absolute values of the coordinates. -/
theorem latticePSum_le_sum_abs {n : ℕ} (x : Fin n → X) :
    latticePSum p x ≤ ∑ i, |x i| := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  have hfun : pSumFunction p n ≤ pSumFunction 1 n := fun a ↦ by
    change ‖WithLp.toLp p a‖ ≤ ‖WithLp.toLp 1 a‖
    simpa only [PiLp.norm_eq_of_L1, PiLp.toLp_apply, Real.norm_eq_abs]
      using norm_toLp_le_sum_abs p a
  exact ((PosHomFunction.functionalCalculus x).monotone hfun).trans_eq (latticePSum_one x)

/-- A lattice p-sum of pairwise disjoint vectors equals the absolute value of their sum,
including the exponent infinity. -/
theorem latticePSum_eq_abs_sum_of_pairwise_isVLDisjoint {n : ℕ} (x : Fin n → X)
    (hd : Pairwise fun i j ↦ IsVLDisjoint (x i) (x j)) :
    latticePSum p x = |∑ i, x i| := by
  have habs : |∑ i, x i| = ∑ i, |x i| := by
    simpa only [one_smul, abs_one] using
      abs_sum_of_pairwise_isVLDisjoint (α := fun _ ↦ (1 : ℝ)) hd
  refine le_antisymm ((latticePSum_le_sum_abs p x).trans_eq habs.symm) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Fin.sum_univ_zero, abs_zero, latticePSum_fin_zero, le_refl]
  have hdabs : Pairwise fun i j ↦ IsVLDisjoint |x i| |x j| :=
    fun _ _ hij ↦ by simpa only [IsVLDisjoint, abs_abs] using hd hij
  rw [habs, sum_eq_sup_of_pairwise_isVLDisjoint_of_nonneg hn (fun i ↦ abs_nonneg (x i)) hdabs]
  exact Finset.sup'_le _ _ (fun i _ ↦ abs_le_latticePSum p x i)

/-- The norm of a finite lattice p-sum is bounded by the sum of the individual norms. -/
theorem norm_latticePSum_le_sum_norm {n : ℕ} (x : Fin n → X) :
    ‖latticePSum p x‖ ≤ ∑ i, ‖x i‖ :=
  (norm_le_norm_of_abs_le_abs ((abs_of_nonneg (latticePSum_nonneg p x)).trans_le
    ((latticePSum_le_sum_abs p x).trans (le_abs_self _)))).trans
      (by simpa only [norm_abs_eq_norm] using norm_sum_le Finset.univ (fun i ↦ |x i|))

/-- Negating every entry leaves a finite lattice p-sum unchanged. -/
@[simp]
theorem latticePSum_neg {n : ℕ} (x : Fin n → X) :
    latticePSum p (fun i ↦ -x i) = latticePSum p x := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_smul] using latticePSum_smul p (-1) x

/-- The difference of two lattice p-sums in absolute value is bounded by the lattice p-sum of the
differences. -/
theorem abs_sub_latticePSum_le {n : ℕ} (x y : Fin n → X) :
    |latticePSum p x - latticePSum p y| ≤ latticePSum p (fun i ↦ x i - y i) := by
  have hbound (a b : Fin n → X) :
      latticePSum p a - latticePSum p b ≤ latticePSum p (fun i ↦ a i - b i) :=
    sub_le_iff_le_add.mpr (by
      simpa only [sub_add_cancel] using latticePSum_add_le p (fun i ↦ a i - b i) b)
  have hneg : (fun i ↦ y i - x i) = (fun i ↦ -(x i - y i)) :=
    funext fun i ↦ (neg_sub (x i) (y i)).symm
  refine abs_le'.mpr ⟨hbound x y, ?_⟩
  simpa only [neg_sub, hneg, latticePSum_neg] using hbound y x

/-- The distance between lattice p-sums is bounded by the sum of the distances between the
coordinates. -/
theorem norm_sub_latticePSum_le_sum_norm {n : ℕ} (x y : Fin n → X) :
    ‖latticePSum p x - latticePSum p y‖ ≤ ∑ i, ‖x i - y i‖ :=
  (norm_le_norm_of_abs_le_abs ((abs_sub_latticePSum_le p x y).trans
    (le_abs_self _))).trans (norm_latticePSum_le_sum_norm p (fun i ↦ x i - y i))

/-- The lattice p-sum of an n-term family is an n-Lipschitz function for the maximum product
norm. -/
theorem lipschitzWith_latticePSum (n : ℕ) :
    LipschitzWith n (latticePSum p : (Fin n → X) → X) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa only [dist_eq_norm, NNReal.coe_natCast, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using
    (norm_sub_latticePSum_le_sum_norm p x y).trans
      (Finset.sum_le_sum (fun i _ ↦ norm_le_pi_norm (x - y) i))

/-- Finite lattice p-sums depend continuously on the family of vectors. -/
@[fun_prop]
theorem continuous_latticePSum {n : ℕ} : Continuous (latticePSum p : (Fin n → X) → X) :=
  (lipschitzWith_latticePSum p n).continuous
