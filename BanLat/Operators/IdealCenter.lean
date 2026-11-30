/-
Authors: Pedro Tradacete
-/

import BanLat.Operators.Orthomorphism
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The ideal center of a vector lattice

Central operators are linear endomorphisms bounded above and below by scalar multiples
of the identity. They preserve every order ideal and form a real subalgebra of the
endomorphism algebra. Band projections belong to the ideal center.
-/

noncomputable section

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]

/-- A central operator is bounded above and below by a nonnegative scalar multiple
of the identity. -/
def IsCentralOperator (T : X →ₗ[ℝ] X) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ -(c • LinearMap.id : X →ₗ[ℝ] X) ≤ T ∧
    T ≤ (c • LinearMap.id : X →ₗ[ℝ] X)

private lemma abs_apply_le_of_bounds {T : X →ₗ[ℝ] X} {c : ℝ}
    (hlo : -(c • LinearMap.id : X →ₗ[ℝ] X) ≤ T)
    (hhi : T ≤ (c • LinearMap.id : X →ₗ[ℝ] X)) {x : X} (hx : 0 ≤ x) :
    |T x| ≤ c • x := by
  exact sup_le (Positive.le_iff.mp hhi x hx)
    (neg_le_of_neg_le (Positive.le_iff.mp hlo x hx))

private lemma abs_apply_le_smul_abs_of_bounds {T : X →ₗ[ℝ] X} {c : ℝ}
    (hlo : -(c • LinearMap.id : X →ₗ[ℝ] X) ≤ T)
    (hhi : T ≤ (c • LinearMap.id : X →ₗ[ℝ] X)) (x : X) :
    |T x| ≤ c • |x| := by
  have h := add_le_add (abs_apply_le_of_bounds hlo hhi (posPart_nonneg x))
    (abs_apply_le_of_bounds hlo hhi (negPart_nonneg x))
  have hsum := (abs_add_le (T x⁺) (-T x⁻)).trans (by simpa only [abs_neg] using h)
  simpa only [← sub_eq_add_neg, ← map_sub, posPart_sub_negPart, ← smul_add,
    posPart_add_negPart] using hsum

/-- Centrality is equivalent to a uniform pointwise bound by the absolute value
of the argument. -/
theorem isCentralOperator_iff_exists_abs_le {T : X →ₗ[ℝ] X} :
    IsCentralOperator T ↔ ∃ c : ℝ, 0 ≤ c ∧ ∀ x : X, |T x| ≤ c • |x| := by
  refine ⟨fun ⟨c, hc, hlo, hhi⟩ ↦ ⟨c, hc, abs_apply_le_smul_abs_of_bounds hlo hhi⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨c, hc, Positive.le_iff.mpr ?_, Positive.le_iff.mpr ?_⟩⟩
  · exact fun x hx ↦ neg_le_of_neg_le <| (neg_le_abs (T x)).trans
      (by simpa only [LinearMap.smul_apply, LinearMap.id_apply, abs_of_nonneg hx] using h x)
  · exact fun x hx ↦ (le_abs_self (T x)).trans
      (by simpa only [LinearMap.smul_apply, LinearMap.id_apply, abs_of_nonneg hx] using h x)

namespace IsCentralOperator

/-- Every central operator is order bounded. -/
theorem isOrderBounded {T : X →ₗ[ℝ] X} (hT : IsCentralOperator T) :
    IsOrderBounded T := by
  obtain ⟨c, hc, h⟩ := isCentralOperator_iff_exists_abs_le.mp hT
  exact fun x hx ↦ ⟨c • x, smul_nonneg hc hx, fun z hz ↦
    (h z).trans (smul_le_smul_of_nonneg_left hz hc)⟩

/-- Every central operator preserves each order ideal. -/
theorem map_mem_orderIdeal {T : X →ₗ[ℝ] X} (hT : IsCentralOperator T)
    (J : OrderIdeal X) {x : X} (hx : x ∈ J) : T x ∈ J := by
  obtain ⟨c, _, h⟩ := isCentralOperator_iff_exists_abs_le.mp hT
  exact J.mem_of_abs_mem (J.solid (J.toSubmodule.smul_mem c (J.abs_mem hx))
    (abs_nonneg (T x)) (h x))

/-- Every central operator preserves all bands. -/
theorem isBandPreserving {T : X →ₗ[ℝ] X} (hT : IsCentralOperator T) :
    IsBandPreserving T :=
  fun B _ hx ↦ hT.map_mem_orderIdeal B.toOrderIdeal hx

/-- Every central operator is an orthomorphism. -/
theorem isOrthomorphism {T : X →ₗ[ℝ] X} (hT : IsCentralOperator T) :
    IsOrthomorphism T :=
  ⟨hT.isOrderBounded, hT.isBandPreserving⟩

/-- The identity operator belongs to the ideal center. -/
theorem id : IsCentralOperator (LinearMap.id : X →ₗ[ℝ] X) :=
  isCentralOperator_iff_exists_abs_le.mpr
    ⟨1, zero_le_one, fun x ↦ by simp only [LinearMap.id_apply, one_smul, le_refl]⟩

/-- The zero operator belongs to the ideal center. -/
theorem zero : IsCentralOperator (0 : X →ₗ[ℝ] X) :=
  isCentralOperator_iff_exists_abs_le.mpr
    ⟨0, le_rfl, fun x ↦ by simp only [LinearMap.zero_apply, abs_zero, zero_smul, le_refl]⟩

/-- The sum of two central operators is central. -/
theorem add {S T : X →ₗ[ℝ] X} (hS : IsCentralOperator S) (hT : IsCentralOperator T) :
    IsCentralOperator (S + T) := by
  obtain ⟨c, hc, hS⟩ := isCentralOperator_iff_exists_abs_le.mp hS
  obtain ⟨d, hd, hT⟩ := isCentralOperator_iff_exists_abs_le.mp hT
  exact isCentralOperator_iff_exists_abs_le.mpr ⟨c + d, add_nonneg hc hd, fun x ↦ by
    simpa only [LinearMap.add_apply, add_smul] using
      (abs_add_le (S x) (T x)).trans (add_le_add (hS x) (hT x))⟩

/-- The negative of a central operator is central. -/
theorem neg {T : X →ₗ[ℝ] X} (hT : IsCentralOperator T) : IsCentralOperator (-T) := by
  obtain ⟨c, hc, h⟩ := isCentralOperator_iff_exists_abs_le.mp hT
  exact isCentralOperator_iff_exists_abs_le.mpr ⟨c, hc, fun x ↦ by
    simpa only [LinearMap.neg_apply, abs_neg] using h x⟩

/-- The difference of two central operators is central. -/
theorem sub {S T : X →ₗ[ℝ] X} (hS : IsCentralOperator S) (hT : IsCentralOperator T) :
    IsCentralOperator (S - T) := by
  simpa only [sub_eq_add_neg] using hS.add hT.neg

/-- Every real scalar multiple of a central operator is central. -/
theorem smul {T : X →ₗ[ℝ] X} (hT : IsCentralOperator T) (r : ℝ) :
    IsCentralOperator (r • T) := by
  obtain ⟨c, hc, h⟩ := isCentralOperator_iff_exists_abs_le.mp hT
  exact isCentralOperator_iff_exists_abs_le.mpr
    ⟨|r| * c, mul_nonneg (abs_nonneg r) hc, fun x ↦ by
      simpa only [LinearMap.smul_apply, abs_smul', mul_smul] using
        smul_le_smul_of_nonneg_left (h x) (abs_nonneg r)⟩

/-- The composition of two central operators is central. -/
theorem comp {S T : X →ₗ[ℝ] X} (hS : IsCentralOperator S) (hT : IsCentralOperator T) :
    IsCentralOperator (S ∘ₗ T) := by
  obtain ⟨c, hc, hS⟩ := isCentralOperator_iff_exists_abs_le.mp hS
  obtain ⟨d, hd, hT⟩ := isCentralOperator_iff_exists_abs_le.mp hT
  exact isCentralOperator_iff_exists_abs_le.mpr ⟨c * d, mul_nonneg hc hd, fun x ↦ by
    simpa only [LinearMap.comp_apply, mul_smul] using
      (hS (T x)).trans (smul_le_smul_of_nonneg_left (hT x) hc)⟩

end IsCentralOperator

/-- A positive operator dominated by a nonnegative scalar multiple of the identity is central. -/
theorem isCentralOperator_of_nonneg_of_le_smul_id {T : X →ₗ[ℝ] X} {c : ℝ}
    (hc : 0 ≤ c) (hT : 0 ≤ T) (hbound : T ≤ c • LinearMap.id) :
    IsCentralOperator T :=
  ⟨c, hc, Positive.le_iff.mpr (fun x hx ↦
    (neg_nonpos.mpr (smul_nonneg hc hx)).trans (Positive.zero_le_iff.mp hT x hx)), hbound⟩

/-- Every band projection belongs to the ideal center. -/
theorem ProjectionBand.bandProjection_isCentralOperator (B : ProjectionBand X) :
    IsCentralOperator B.bandProjection :=
  isCentralOperator_of_nonneg_of_le_smul_id zero_le_one B.bandProjection_nonneg
    (by simpa only [one_smul] using B.bandProjection_le_id)

/-- The ideal center is the real subalgebra of central linear endomorphisms. -/
def idealCenter (X : Type*) [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [VectorLattice X] : Subalgebra ℝ (Module.End ℝ X) where
  carrier := {T | IsCentralOperator T}
  add_mem' := IsCentralOperator.add
  mul_mem' := IsCentralOperator.comp
  algebraMap_mem' r := by
    simpa only [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, Set.mem_ofPred_eq] using
      (IsCentralOperator.id (X := X)).smul r

/-- Membership in the ideal center means centrality of the underlying linear map. -/
@[simp]
theorem mem_idealCenter {T : Module.End ℝ X} : T ∈ idealCenter X ↔ IsCentralOperator T :=
  Iff.rfl
