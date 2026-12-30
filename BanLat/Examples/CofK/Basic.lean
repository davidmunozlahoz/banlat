/-
Authors: David Muñoz-Lahoz, Alberto Salguero-Alarcón
-/

import BanLat.AMSpace.Basic
import BanLat.Normed
import BanLat.Operators.Positive
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Lattice

/-!
# Banach lattices of continuous functions

For compact `K` and a Banach lattice `X`, the space `C(K, X)` is a Banach lattice
with the supremum norm and pointwise order. For real-valued functions it is
an AM-space with the constant `1` function as unit.
-/

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

section VectorValued

omit [CompactSpace K] in
/-- Continuous functions into a topological vector lattice form a vector lattice pointwise. -/
noncomputable instance instVectorLatticeCofK {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsTopologicalAddGroup X] [TopologicalLattice X] [ContinuousConstSMul ℝ X] :
    VectorLattice C(K, X) where
  smul_le_smul_of_nonneg_left {_} ha {_ _} h x := smul_le_smul_of_nonneg_left (h x) ha

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]

/-- The supremum norm on continuous functions into a lattice with a solid norm is solid. -/
instance instHasSolidNormCofK [HasSolidNorm X] : HasSolidNorm C(K, X) where
  solid {_ g} h := (ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun x ↦
    (HasSolidNorm.solid (h x)).trans (ContinuousMap.norm_coe_le_norm g x)

variable [NormedVectorLattice X]

/-- Continuous functions on a compact space into a normed vector lattice
form a normed vector lattice. -/
noncomputable instance instNormedVectorLatticeCofK :
    NormedVectorLattice C(K, X) where

/-- Continuous functions on a compact space into a Banach lattice form a Banach lattice. -/
noncomputable instance instBanachLatticeCofK [CompleteSpace X] : BanachLattice C(K, X) where

end VectorValued

/-! ### AM-space with unit -/

omit [CompactSpace K] in
/-- For every `f, g ∈ C(K, ℝ)`, `f ⊓ g = 0` iff their pointwise product is zero. -/
private theorem mul_eq_zero_of_inf_eq_zero {f g : C(K, ℝ)}
    (hfg : f ⊓ g = 0) : f * g = 0 := by
  ext t
  have ht := congrArg (fun h : C(K, ℝ) => h t) hfg
  change min (f t) (g t) = 0 at ht
  rcases le_total (f t) (g t) with h | h
  · have : f t = 0 := by simpa [min_eq_left h] using ht
    simp [this]
  · have : g t = 0 := by simpa [min_eq_right h] using ht
    simp [this]

/-- The constant `1` function is a `StrongOrderUnit` in `C(K, ℝ)`. -/
private theorem one_strongOrderUnit : StrongOrderUnit (1 : C(K, ℝ)) := by
  refine ⟨?_, fun f => ⟨‖f‖, norm_nonneg f, ?_⟩⟩
  · rw [ContinuousMap.le_def]
    intro t
    simp
  rw [ContinuousMap.le_def]
  intro t
  simpa [ContinuousMap.abs_apply, ContinuousMap.smul_apply, Real.norm_eq_abs] using
    ContinuousMap.norm_coe_le_norm f t

/-- For every `f ∈ C(K, ℝ)`, `‖f‖_∞ = inf{λ>0, |f| ≤ λ · 1}`. -/
private theorem norm_eq_gaugeNorm_one (f : C(K, ℝ)) :
    ‖f‖ = OrderIdeal.gaugeNorm (1 : C(K, ℝ)) f := by
  have hf : f ∈ OrderIdeal.principal (1 : C(K, ℝ)) := by
    refine ⟨‖f‖, norm_nonneg f, ?_⟩
    rw [ContinuousMap.le_def]
    intro t
    simpa [ContinuousMap.abs_apply, ContinuousMap.smul_apply, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm f t
  apply le_antisymm
  · apply (ContinuousMap.norm_le f (OrderIdeal.gaugeNorm_nonneg 1 f)).mpr
    intro t
    have ht := ContinuousMap.le_def.mp
      (OrderIdeal.abs_le_gaugeNorm_smul_abs (1 : C(K, ℝ)) hf) t
    simpa [ContinuousMap.abs_apply, ContinuousMap.smul_apply, Real.norm_eq_abs] using ht
  · apply OrderIdeal.gaugeNorm_le_of_abs_le 1 (norm_nonneg f)
    rw [ContinuousMap.le_def]
    intro t
    simpa [ContinuousMap.abs_apply, ContinuousMap.smul_apply, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm f t

/-- With the constant-one function as its distinguished unit, `C(K, ℝ)` is an
AM-space with unit. -/
noncomputable instance instAMSpaceWithUnitCofK : AMSpaceWithUnit C(K, ℝ) where
  norm_add_eq_max_of_inf_eq_zero hfg :=
    ContinuousMap.norm_add_eq_max (mul_eq_zero_of_inf_eq_zero hfg)
  unit := 1
  strongOrderUnit_unit := one_strongOrderUnit
  norm_eq_gaugeNorm := norm_eq_gaugeNorm_one

namespace ContinuousMap

/-! ## Positive operators -/

/-- A positive linear functional on `C(K, ℝ)` is bounded by its value at `1`
times the supremum norm. -/
theorem abs_apply_le_norm_mul_one {φ : C(K, ℝ) →ₗ[ℝ] ℝ}
    (hφ : Positive φ) (f : C(K, ℝ)) : |φ f| ≤ ‖f‖ * φ 1 := by
  calc
    |φ f| ≤ φ |f| := hφ.abs_le_map_abs f
    _ ≤ φ (‖f‖ • 1) := (Positive.monotone_iff.mpr hφ)
      (ContinuousMap.le_def.mpr fun x ↦ by
        simpa only [ContinuousMap.abs_apply, ContinuousMap.smul_apply,
          ContinuousMap.one_apply, smul_eq_mul, mul_one, Real.norm_eq_abs] using
          f.norm_coe_le_norm x)
    _ = ‖f‖ * φ 1 := by rw [map_smul, smul_eq_mul]

variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
  [CompactSpace K] [CompactSpace L]

omit [CompactSpace L] in
/-- A positive unital operator `T : C(K, ℝ) → C(L, ℝ)` satisfies
`|T f| ≤ ‖f‖ • 1` for every `f ∈ C(K, ℝ)`. -/
private lemma abs_apply_le_norm_smul_one {T : C(K, ℝ) →L[ℝ] C(L, ℝ)}
    (hT : Positive T.toLinearMap) (hOne : T 1 = 1) (f : C(K, ℝ)) :
    |T f| ≤ ‖f‖ • (1 : C(L, ℝ)) := by
  refine ContinuousMap.le_def.mpr fun x ↦ ?_
  have hpos : Positive ((evalCLM ℝ x).toLinearMap.comp T.toLinearMap) :=
    fun g hg ↦ ContinuousMap.le_def.mp (hT g hg) x
  simpa [hOne] using abs_apply_le_norm_mul_one hpos f

/-- A positive unital operator `T : C(K, ℝ) → C(L, ℝ)` is a contraction,
even if `K` or `L` is empty. -/
theorem norm_le_one_of_positive_of_map_one
    {T : C(K, ℝ) →L[ℝ] C(L, ℝ)} (hT : Positive T.toLinearMap) (hOne : T 1 = 1) :
    ‖T‖ ≤ 1 :=
  T.opNorm_le_bound zero_le_one fun f ↦
    (ContinuousMap.norm_le _ (mul_nonneg zero_le_one (norm_nonneg f))).mpr fun x ↦ by
      simpa only [one_mul, Real.norm_eq_abs, ContinuousMap.abs_apply,
        ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] using
        ContinuousMap.le_def.mp (abs_apply_le_norm_smul_one hT hOne f) x

/-- If `K` and `L` are nonempty, every positive unital operator
`T : C(K, ℝ) → C(L, ℝ)` has norm one. -/
theorem norm_eq_one_of_positive_of_map_one [Nonempty K] [Nonempty L]
    {T : C(K, ℝ) →L[ℝ] C(L, ℝ)} (hT : Positive T.toLinearMap) (hOne : T 1 = 1) :
    ‖T‖ = 1 :=
  le_antisymm (norm_le_one_of_positive_of_map_one hT hOne) (by
    simpa only [hOne, norm_one, mul_one] using T.le_opNorm (1 : C(K, ℝ)))

/-- A unital linear contraction `T : C(K, ℝ) → C(L, ℝ)` is positive. -/
theorem positive_of_norm_le_one_of_map_one
    {T : C(K, ℝ) →L[ℝ] C(L, ℝ)} (hT : ‖T‖ ≤ 1) (hOne : T 1 = 1) :
    Positive T.toLinearMap :=
  fun f hf ↦
    have hbound : ‖‖f‖ • (1 : C(K, ℝ)) - f‖ ≤ ‖f‖ :=
      (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
        have hx := (Real.le_norm_self _).trans (f.norm_coe_le_norm x)
        by simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
             smul_eq_mul, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hx)] using
             sub_le_self ‖f‖ (show 0 ≤ f x from ContinuousMap.le_def.mp hf x)
    ContinuousMap.le_def.mpr fun y ↦
      have hy := ((T _).norm_coe_le_norm y).trans (T.le_of_opNorm_le_of_le hT hbound)
      (sub_le_self_iff ‖f‖).mp (show ‖f‖ - T f y ≤ ‖f‖ from by
        simpa only [map_sub, map_smul, hOne, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
          ContinuousMap.one_apply, smul_eq_mul, mul_one, one_mul] using
          (Real.le_norm_self _).trans hy)

end ContinuousMap
