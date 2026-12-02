/-
Authors: Pedro Tradacete
-/

import BanLat.FunctionalCalculus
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
