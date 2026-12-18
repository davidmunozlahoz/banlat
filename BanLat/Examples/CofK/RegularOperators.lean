/-
Authors: Alberto Salguero-Alarcón
-/

import BanLat.Examples.CofK.Basic
import BanLat.Operators.Complemented
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.TietzeExtension

/-!
# Regular averaging and extension operators

Let `K` and `L` be compact Hausdorff spaces. Given `θ : L → K` a continuous map,
we will write `θ* : C(K, ℝ) → C(L, ℝ)` for the map `θ* f = f ∘ θ`.

For continuous maps `π : L → K` and `e : L → K`, we have

 - `π` is onto ↔ `π*` is an isometric embedding.
 - `e` is an embedding ↔ `e*` is onto.

A *regular averaging operator* `T : C(L, ℝ) → C(K, ℝ)` for a continuous map `π : L → K`
(necessarily onto) is a positive linear operator satisfying `T 1 = 1` and
`T (π* f) = f` for every `f ∈ C(K, ℝ)`.

A *regular extension operator* `T : C(L, ℝ) → C(K, ℝ)` for a continuous map `e : L → K`
(necessarily an embedding) is a positive linear operator satisfying `T 1 = 1` and
`e*(T f) = f` for every `f ∈ C(L, ℝ)`.
-/

namespace ContinuousMap

variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]

/-! ## Composition operators -/
/-- For every continuous map `θ : L → K`,
the composition operator `θ* : C(K, ℝ) → C(L, ℝ)` is positive. -/
lemma positive_compCLM (θ : C(L, K)) : Positive (compCLM ℝ ℝ θ).toLinearMap :=
  fun _ hf ↦ ContinuousMap.le_def.mpr fun x ↦ ContinuousMap.le_def.mp hf (θ x)

/-- Let `π : L → K` be continuous, with `L` compact and `K` compact Hausdorff.
If `π* : C(K, ℝ) → C(L, ℝ)` is injective, then `π` is surjective. -/
theorem surjective_of_injective_compCLM [CompactSpace K] [CompactSpace L] [T2Space K]
    (π : C(L, K)) (hπ : Function.Injective (compCLM ℝ ℝ π)) : Function.Surjective π :=
  fun y ↦ Classical.byContradiction fun hy ↦
    let ⟨f, hf, hfy, _⟩ := exists_continuous_zero_one_of_isClosed
      (isCompact_range π.continuous).isClosed (isClosed_singleton : IsClosed ({y} : Set K))
      (Set.disjoint_singleton_right.mpr hy)
    have hzero : compCLM ℝ ℝ π f = 0 := ContinuousMap.ext fun x ↦ hf ⟨x, rfl⟩
    have h : f = 0 := hπ (hzero.trans (map_zero (compCLM ℝ ℝ π)).symm)
    zero_ne_one ((congrArg (fun g : C(K, ℝ) ↦ g y) h).symm.trans (hfy (Set.mem_singleton y)))

/-- Let `π : L → K` be continuous, with `L` compact and `K` compact Hausdorff.
Then `π* : C(K, ℝ) → C(L, ℝ)` is an isometric embedding if and only if `π` is surjective. -/
theorem isometry_compCLM_iff [CompactSpace K] [CompactSpace L] [T2Space K]
    (π : C(L, K)) : Isometry (compCLM ℝ ℝ π) ↔ Function.Surjective π :=
  ⟨fun h ↦ surjective_of_injective_compCLM π h.injective,
    fun hπ ↦ AddMonoidHomClass.isometry_of_norm (compCLM ℝ ℝ π) fun f ↦
      (f.comp π).norm_eq_iSup_norm.trans
        ((hπ.iSup_comp fun x ↦ ‖f x‖).trans f.norm_eq_iSup_norm.symm)⟩

/-- Let `e : L → K` be continuous, with `L` compact Hausdorff and `K` Hausdorff.
If `e* : C(K, ℝ) → C(L, ℝ)` is surjective, then `e` is an embedding. -/
theorem isEmbedding_of_surjective_compCLM [CompactSpace L] [T2Space L] [T2Space K]
    (e : C(L, K)) (he : Function.Surjective (compCLM ℝ ℝ e)) : Topology.IsEmbedding e :=
  (e.continuous.isClosedEmbedding fun x y hxy ↦ Classical.byContradiction fun hne ↦
    let ⟨f, hf, hdiff⟩ := separatesPoints_continuous_of_t35Space hne
    let ⟨g, hg⟩ := he ⟨f, hf⟩
    have h (z : L) : g (e z) = f z := congrArg (fun u : C(L, ℝ) ↦ u z) hg
    hdiff ((h x).symm.trans ((congrArg g hxy).trans (h y)))).isEmbedding

/-- Let `e : L → K` be continuous, with `L` compact Hausdorff and `K` normal Hausdorff.
Then `e* : C(K, ℝ) → C(L, ℝ)` is surjective if and only if `e` is an embedding. -/
theorem surjective_compCLM_iff [CompactSpace L] [T2Space L] [T2Space K] [NormalSpace K]
    (e : C(L, K)) : Function.Surjective (compCLM ℝ ℝ e) ↔ Topology.IsEmbedding e :=
  ⟨isEmbedding_of_surjective_compCLM e,
    fun he f ↦ f.exists_extension (e.continuous.isClosedEmbedding he.injective)⟩

/-! ## Regular averaging and extension operators -/
/-- A regular averaging operator `T : C(L, ℝ) → C(K, ℝ)` for a continuous map `π : L → K`
is a positive unital left inverse of `π*`. -/
def IsRegularAveragingOperator (π : C(L, K)) (T : C(L, ℝ) →L[ℝ] C(K, ℝ)) : Prop :=
  Positive T.toLinearMap ∧ T 1 = 1 ∧ Function.LeftInverse T (compCLM ℝ ℝ π)

/-- A regular extension operator `T : C(L, ℝ) → C(K, ℝ)` for a continuous map `e : L → K`
is a positive unital right inverse of `e*`. -/
def IsRegularExtensionOperator (e : C(L, K)) (T : C(L, ℝ) →L[ℝ] C(K, ℝ)) : Prop :=
  Positive T.toLinearMap ∧ T 1 = 1 ∧ Function.RightInverse T (compCLM ℝ ℝ e)

variable {π e : C(L, K)} {T : C(L, ℝ) →L[ℝ] C(K, ℝ)}

/-- A regular averaging operator for `π : L → K` is a left inverse of `π*`. -/
theorem IsRegularAveragingOperator.leftInverse
    (hT : IsRegularAveragingOperator π T) : Function.LeftInverse T (compCLM ℝ ℝ π) :=
  hT.2.2

/-- A regular extension operator for `e : L → K` is a right inverse of `e*`. -/
theorem IsRegularExtensionOperator.rightInverse
    (hT : IsRegularExtensionOperator e T) : Function.RightInverse T (compCLM ℝ ℝ e) :=
  hT.2.2

/-- If a continuous map from a compact space to a compact Hausdorff space
admits a regular averaging operator, then it is surjective. -/
theorem IsRegularAveragingOperator.surjective
    [CompactSpace K] [CompactSpace L] [T2Space K]
    (hT : IsRegularAveragingOperator π T) : Function.Surjective π :=
  surjective_of_injective_compCLM π hT.leftInverse.injective

/-- If a continuous map from a compact Hausdorff space to a Hausdorff space admits
a regular extension operator, then it is an embedding. -/
theorem IsRegularExtensionOperator.isEmbedding [CompactSpace L] [T2Space L] [T2Space K]
    (hT : IsRegularExtensionOperator e T) : Topology.IsEmbedding e :=
  isEmbedding_of_surjective_compCLM e hT.rightInverse.surjective

/-- A regular averaging operator is positive. -/
theorem IsRegularAveragingOperator.positive
    (hT : IsRegularAveragingOperator π T) : Positive T.toLinearMap :=
  hT.1

/-- A regular averaging operator preserves the constant function `1`. -/
theorem IsRegularAveragingOperator.map_one
    (hT : IsRegularAveragingOperator π T) : T 1 = 1 :=
  hT.2.1

/-- A regular extension operator is positive. -/
theorem IsRegularExtensionOperator.positive
    (hT : IsRegularExtensionOperator e T) : Positive T.toLinearMap :=
  hT.1

/-- A regular extension operator preserves the constant function `1`. -/
theorem IsRegularExtensionOperator.map_one
    (hT : IsRegularExtensionOperator e T) : T 1 = 1 :=
  hT.2.1

variable {M : Type*} [TopologicalSpace M] {S : C(K, ℝ) →L[ℝ] C(M, ℝ)}

/-- The composition of two regular averaging operators is a regular averaging operator
for the composite map. -/
theorem IsRegularAveragingOperator.comp {ρ : C(K, M)}
    (hS : IsRegularAveragingOperator ρ S) (hT : IsRegularAveragingOperator π T) :
    IsRegularAveragingOperator (ρ.comp π) (S.comp T) :=
  ⟨fun f hf ↦ hS.positive _ (hT.positive f hf),
    (congrArg S hT.map_one).trans hS.map_one, hT.leftInverse.comp hS.leftInverse⟩

/-- The composition of two regular extension operators is a regular extension operator
for the composite map. -/
theorem IsRegularExtensionOperator.comp {i : C(K, M)}
    (hS : IsRegularExtensionOperator i S) (hT : IsRegularExtensionOperator e T) :
    IsRegularExtensionOperator (i.comp e) (S.comp T) :=
  ⟨fun f hf ↦ hS.positive _ (hT.positive f hf),
    (congrArg S hT.map_one).trans hS.map_one, hT.rightInverse.comp hS.rightInverse⟩

variable [CompactSpace K] [CompactSpace L]

/-- A regular averaging operator is a contraction. -/
theorem IsRegularAveragingOperator.norm_le_one
    (hT : IsRegularAveragingOperator π T) : ‖T‖ ≤ 1 :=
  norm_le_one_of_positive_of_map_one hT.positive hT.map_one

/-- A regular averaging operator between nonempty compact spaces has norm one. -/
theorem IsRegularAveragingOperator.norm_eq_one [Nonempty K] [Nonempty L]
    (hT : IsRegularAveragingOperator π T) : ‖T‖ = 1 :=
  norm_eq_one_of_positive_of_map_one hT.positive hT.map_one

/-- A regular extension operator is a contraction. -/
theorem IsRegularExtensionOperator.norm_le_one
    (hT : IsRegularExtensionOperator e T) : ‖T‖ ≤ 1 :=
  norm_le_one_of_positive_of_map_one hT.positive hT.map_one

/-- A regular extension operator between nonempty compact spaces has norm one. -/
theorem IsRegularExtensionOperator.norm_eq_one [Nonempty K] [Nonempty L]
    (hT : IsRegularExtensionOperator e T) : ‖T‖ = 1 :=
  norm_eq_one_of_positive_of_map_one hT.positive hT.map_one

/-- A regular averaging operator for `π : L → K` makes the composition map
`π*` a positive isometric embedding with a positive contractive left inverse. -/
theorem IsRegularAveragingOperator.isPositiveContractiveRetract
    (hT : IsRegularAveragingOperator π T) :
    PositiveComplemented.IsPositiveContractiveRetract (compCLM ℝ ℝ π) :=
  have hπ := positive_compCLM π
  ⟨T, hπ, hT.positive, hT.leftInverse, norm_le_one_of_positive_of_map_one hπ rfl, hT.norm_le_one⟩

/-- A regular extension operator for `e : L → K` is a positive isometric embedding
with the composition map `e*` as a positive contractive left inverse. -/
theorem IsRegularExtensionOperator.isPositiveContractiveRetract
    (hT : IsRegularExtensionOperator e T) :
    PositiveComplemented.IsPositiveContractiveRetract T :=
  have he := positive_compCLM e
  ⟨compCLM ℝ ℝ e, hT.positive, he, hT.rightInverse, hT.norm_le_one,
    norm_le_one_of_positive_of_map_one he rfl⟩

end ContinuousMap
