/-
Authors: Alberto Salguero-Alarcón
-/

import BanLat.Examples.CofK.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Representation of operators between real C(K)-spaces

For compact Hausdorff spaces `K` and `L`, each bounded linear operator `T : C(L, ℝ) → C(K, ℝ)`
corresponds to a unique weak-* continuous map `μ : K → M(L)`, where `M(L)` is the space of
measures on `L`. For every `f ∈ C(L, ℝ)` and `x ∈ K`, we have
`(Tf)(x) = ∫ f d(μ(x))` and `‖T‖ = sup {‖μ(x)‖ | x ∈ K}`.

Throughout this file, measures are *finite regular signed Borel measures*
unless otherwise stated.
-/

open MeasureTheory
open scoped Topology

/-- The weak-* topology on the space `M(L)` of regular signed measures
induced by the duality with `C(L, ℝ)`. -/
noncomputable abbrev MofK.weakStarTopology (L : Type*) [TopologicalSpace L]
    [CompactSpace L] [T2Space L]
    [MeasurableSpace L] [BorelSpace L] : TopologicalSpace (MofK L) :=
  TopologicalSpace.induced (fun ν : MofK L ↦ ν.toDual.toWeakDual) inferInstance

namespace ContinuousMap

variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L] [CompactSpace K]

variable [CompactSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]

omit [CompactSpace K] in
/-- A map `μ : K → M(L)` is continuous (when `M(L)` carries the weak-* topology)
if and only if for every `f ∈ C(L)`, the map `x ↦ ∫ f d(μ(x))` is continuous. -/
theorem continuous_weakStar_iff (μ : K → MofK L) :
    Continuous[_, MofK.weakStarTopology L] μ ↔
      ∀ f : C(L, ℝ), Continuous fun x ↦ (μ x).toDual f :=
  continuous_induced_rng.trans
    ⟨fun h f ↦ (WeakDual.eval_continuous f).comp h,
      fun h ↦ WeakDual.continuous_of_continuous_eval h⟩

omit [T2Space L] [MeasurableSpace L] [BorelSpace L] in
/-- A weak-* continuous map `μ : K → C(L, ℝ)*` defines a bounded linear
operator `T : C(L, ℝ) → C(K, ℝ)`. Boundedness of `T` follows from the
Banach-Steinhaus theorem. -/
private lemma exists_operator_of_continuous_eval
    (μ : K → StrongDual ℝ C(L, ℝ)) (hc : ∀ f, Continuous fun x ↦ μ x f) :
    ∃ T : C(L, ℝ) →L[ℝ] C(K, ℝ), ∀ f x, T f x = μ x f :=
  let A : C(L, ℝ) →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun f ↦ ⟨fun x ↦ μ x f, hc f⟩
      map_add' := fun f g ↦ ContinuousMap.ext fun x ↦ map_add (μ x) f g
      map_smul' := fun c f ↦ ContinuousMap.ext fun x ↦ map_smul (μ x) c f }
  let ⟨C, hC⟩ := banach_steinhaus (g := μ) fun f ↦
    ⟨‖A f‖, fun x ↦ (A f).norm_coe_le_norm x⟩
  have hb (f : C(L, ℝ)) : ‖A f‖ ≤ max C 0 * ‖f‖ :=
    (ContinuousMap.norm_le _ (mul_nonneg (le_max_right _ _) (norm_nonneg _))).mpr fun x ↦
      (μ x).le_of_opNorm_le ((hC x).trans (le_max_left _ _)) f
  ⟨A.mkContinuous _ hb, fun _ _ ↦ rfl⟩

/-- A weak-* continuous map `μ : K → M(L)` defines a unique bounded linear operator
`T : C(L, ℝ) → C(K, ℝ)` by the formula `(Tf)(x) = ∫ f d(μ(x))`. -/
theorem existsUnique_operator_of_continuous_weakStar (μ : K → MofK L)
    (hμ : Continuous[_, MofK.weakStarTopology L] μ) :
    ∃! T : C(L, ℝ) →L[ℝ] C(K, ℝ), ∀ (f : C(L, ℝ)) (x : K), (μ x).toDual f = T f x :=
  let ⟨T, hT⟩ := exists_operator_of_continuous_eval (fun x ↦ (μ x).toDual)
    ((continuous_weakStar_iff μ).mp hμ)
  ⟨T, fun f x ↦ (hT f x).symm, fun _ hS ↦ ContinuousLinearMap.ext fun f ↦
    ContinuousMap.ext fun x ↦ (hS f x).symm.trans (hT f x).symm⟩

omit [CompactSpace K] in
/-- Conversely, each bounded linear operator `T : C(L, ℝ) → C(K, ℝ)` admits
a unique weak-* continuous map `μ : K → M(L)` such that
`(Tf)(x) = ∫ f d(μ(x))` for every `f ∈ C(L)` and `x ∈ K`. -/
theorem existsUnique_representingMeasure (T : C(L, ℝ) →L[ℝ] C(K, ℝ)) :
    ∃! μ : K → MofK L, Continuous[_, MofK.weakStarTopology L] μ ∧
      ∀ (f : C(L, ℝ)) (x : K), (μ x).toDual f = T f x :=
  let φ : K → StrongDual ℝ C(L, ℝ) := fun x ↦ (evalCLM ℝ x).comp T
  let μ := fun x ↦ (φ x).toMofK
  have hint (f : C(L, ℝ)) (x : K) : (μ x).toDual f = T f x :=
    congrArg (fun ψ : StrongDual ℝ C(L, ℝ) ↦ ψ f) (StrongDual.toDual_toMofK (φ x))
  ⟨μ, ⟨(continuous_weakStar_iff μ).mpr fun f ↦
    (T f).continuous.congr fun x ↦ (hint f x).symm, hint⟩,
    fun _ hν ↦ funext fun x ↦ (MofK.dualEquiv (K := L)).toLinearIsometryEquiv.injective
      (ContinuousLinearMap.ext fun f ↦ (hν.2 f x).trans (hint f x).symm)⟩

/-- If `T : C(L, ℝ) → C(K, ℝ)` is a bounded linear operator and `μ : K → M(L)`
satisfies `(Tf)(x) = ∫ f d(μ(x))` for every `f ∈ C(L)` and `x ∈ K`, then
`‖T‖ = sup {‖μ(x)‖ | x ∈ K}`. -/
theorem norm_eq_iSup_norm_of_representingMeasure (T : C(L, ℝ) →L[ℝ] C(K, ℝ))
    (μ : K → MofK L) (h : ∀ (f : C(L, ℝ)) (x : K), (μ x).toDual f = T f x) :
    ‖T‖ = ⨆ x, ‖μ x‖ :=
  have hn (x : K) : ‖(μ x).toDual‖ = ‖μ x‖ :=
    (MofK.dualEquiv (K := L)).toLinearIsometryEquiv.norm_map (μ x)
  have hb (x : K) : ‖μ x‖ ≤ ‖T‖ :=
    (hn x).symm.trans_le ((μ x).toDual.opNorm_le_bound (norm_nonneg T) fun f ↦
      (congrArg norm (h f x)).trans_le (((T f).norm_coe_le_norm x).trans (T.le_opNorm f)))
  have hbdd : BddAbove (Set.range fun x ↦ ‖μ x‖) := ⟨‖T‖, Set.forall_mem_range.mpr hb⟩
  have hnonneg : 0 ≤ ⨆ x, ‖μ x‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  le_antisymm
    (T.opNorm_le_bound hnonneg fun f ↦
      (ContinuousMap.norm_le _ (mul_nonneg hnonneg (norm_nonneg f))).mpr fun x ↦
        (congrArg norm (h f x)).symm.trans_le
          ((μ x).toDual.le_of_opNorm_le ((hn x).trans_le (le_ciSup hbdd x)) f))
    (Real.iSup_le hb (norm_nonneg T))

end ContinuousMap

namespace ContinuousMap

variable {L K : Type*} [TopologicalSpace L] [TopologicalSpace K]
  [CompactSpace L] [MeasurableSpace L] [BorelSpace L]

/-! ## Representation of positive operators -/

/-- A positive operator `T : C(L, ℝ) → C(K, ℝ)` admits a weak-* continuous map
`μ : K → M(L)₊` such that `(Tf)(x) = ∫ f d(μ(x))`. Each measure `μ(x)` has mass `(T1)(x)`. -/
theorem exists_finiteMeasure_of_positive [T2Space L]
    (T : C(L, ℝ) →L[ℝ] C(K, ℝ)) (hT : Positive T.toLinearMap) :
    ∃ μ : C(K, FiniteMeasure L), (∀ x, (μ x : Measure L).Regular) ∧
      (∀ x, (μ x : Measure L).real Set.univ = T 1 x) ∧
      ∀ (f : C(L, ℝ)) (x : K), ∫ y, f y ∂(μ x : Measure L) = T f x :=
  let φ : K → StrongDual ℝ C(L, ℝ) := fun x ↦ (evalCLM ℝ x).comp T
  have hp (x : K) : 0 ≤ φ x :=
    StrongDual.nonneg_iff.mpr fun f hf ↦ ContinuousMap.le_def.mp (hT f hf) x
  let μ : K → FiniteMeasure L := fun x ↦ ⟨(φ x).measureOfNonneg (hp x), inferInstance⟩
  have hint (f : C(L, ℝ)) (x : K) : ∫ y, f y ∂(μ x : Measure L) = T f x :=
    (φ x).integral_measureOfNonneg (hp x) f
  have hc : Continuous μ :=
    FiniteMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
      fun f ↦ (T f).continuous.congr fun x ↦ (hint f x).symm
  ⟨⟨μ, hc⟩, fun x ↦ inferInstanceAs ((φ x).measureOfNonneg (hp x)).Regular,
    fun x ↦ (φ x).measureOfNonneg_real_univ (hp x), hint⟩

/-- A weak-* continuous map `μ : K → M(L)₊` defines a positive bounded linear operator
`T : C(L, ℝ) → C(K, ℝ)` by the formula `(Tf)(x) = ∫ f d(μ(x))`. -/
theorem exists_positive_of_finiteMeasure [CompactSpace K]
    (μ : C(K, FiniteMeasure L)) :
    ∃ T : C(L, ℝ) →L[ℝ] C(K, ℝ), Positive T.toLinearMap ∧
      ∀ (f : C(L, ℝ)) (x : K), T f x = ∫ y, f y ∂(μ x : Measure L) :=
  let φ := fun x ↦ signedMeasureFunctional (μ x : Measure L).toSignedMeasure
  have heval (f : C(L, ℝ)) (x : K) : φ x f = ∫ y, f y ∂(μ x : Measure L) :=
    signedMeasureIntegral_toSignedMeasure _ f
  have hc (f : C(L, ℝ)) : Continuous fun x ↦ φ x f :=
    ((FiniteMeasure.continuous_integral_continuousMap f).comp μ.continuous).congr
      fun x ↦ (heval f x).symm
  let ⟨T, ht⟩ := exists_operator_of_continuous_eval φ hc
  have hint (f : C(L, ℝ)) (x : K) : T f x = ∫ y, f y ∂(μ x : Measure L) :=
    (ht f x).trans (heval f x)
  have hT : Positive T.toLinearMap := fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦
    (integral_nonneg (μ := (μ x : Measure L)) (ContinuousMap.le_def.mp hf)).trans_eq
      (hint f x).symm
  ⟨T, hT, hint⟩

/-! ## Representation of positive unital operators -/

/-- Each positive unital operator `T : C(L, ℝ) → C(K, ℝ)` admits a weak-* continuous map
`μ` from `K` to the regular probability measures on `L` such that
`(Tf)(x) = ∫ f d(μ(x))` for every `f ∈ C(L)` and `x ∈ K`. -/
theorem exists_probabilityMeasure_of_positive_of_map_one [T2Space L]
    (T : C(L, ℝ) →L[ℝ] C(K, ℝ)) (hT : Positive T.toLinearMap) (hOne : T 1 = 1) :
    ∃ μ : C(K, ProbabilityMeasure L), (∀ x, (μ x : Measure L).Regular) ∧
      ∀ (f : C(L, ℝ)) (x : K), ∫ y, f y ∂(μ x : Measure L) = T f x :=
  let ⟨μ, hreg, hmass, hint⟩ := exists_finiteMeasure_of_positive T hT
  have hp (x : K) : IsProbabilityMeasure (μ x : Measure L) :=
    isProbabilityMeasure_iff_real.mpr ((hmass x).trans (congrArg (fun g : C(K, ℝ) ↦ g x) hOne))
  let ν : K → ProbabilityMeasure L := fun x ↦ ⟨μ x, hp x⟩
  have hc : Continuous ν := continuous_induced_rng.mpr μ.continuous
  ⟨⟨ν, hc⟩, hreg, hint⟩

/-- A weak-* continuous map `μ` from `K` to the probability measures on `L` defines a
positive unital operator `T : C(L, ℝ) → C(K, ℝ)` by the formula `(Tf)(x) = ∫ f d(μ(x))`. -/
theorem exists_positive_unital_of_probabilityMeasure [CompactSpace K]
    (μ : C(K, ProbabilityMeasure L)) :
    ∃ T : C(L, ℝ) →L[ℝ] C(K, ℝ), Positive T.toLinearMap ∧ T 1 = 1 ∧
      ∀ (f : C(L, ℝ)) (x : K), T f x = ∫ y, f y ∂(μ x : Measure L) :=
  let ν : C(K, FiniteMeasure L) :=
    ⟨fun x ↦ (μ x).toFiniteMeasure, ProbabilityMeasure.toFiniteMeasure_continuous.comp μ.continuous⟩
  let ⟨T, hT, hint⟩ := exists_positive_of_finiteMeasure ν
  have heval (x : K) : T 1 x = ∫ y, (1 : C(L, ℝ)) y ∂(μ x : Measure L) := hint 1 x
  ⟨T, hT, ContinuousMap.ext fun x ↦ (heval x).trans (by simp), hint⟩

end ContinuousMap
