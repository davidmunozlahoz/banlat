/-
Authors: Alberto Salguero-Alarcón
-/

import BanLat.Examples.CofK.Basic
import BanLat.Operators.Complemented
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma

/-!
# Regular averaging and extension operators

Let `K` and `L` be compact Hausdorff spaces:

 - A *regular averaging operator* `T : C(K) → C(L)` for a continuous map `π : K → L`,
which is necessarily surjective, is a positive linear operator satisfying `T 1 = 1`
and `T (f ∘ π) = f` for every `f ∈ C(L)`.

 - A *regular extension operator* `T : C(K) → C(L)` for a continuous map `e : K → L`,
which is necessarily an embedding, is a positive linear operator satisfying `T 1 = 1`
and `(T f) ∘ e = f` for every `f ∈ C(K)`.

The definitions make sense for arbitrary topological spaces, but
we shall mainly be concerned with compact Hausdorff spaces.
-/

namespace ContinuousMap

variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]

/-- A regular averaging operator `T: C(K) → C(L)` is a positive unital
left inverse of pullback along a map `π : C(K,L)`. -/
def IsRegularAveragingOperator (π : C(K, L)) (T : C(K, ℝ) →L[ℝ] C(L, ℝ)) : Prop :=
  Positive T.toLinearMap ∧ T 1 = 1 ∧ Function.LeftInverse T (compCLM ℝ ℝ π)

/-- A regular extension operator `T: C(K) → C(L)` is a positive unital
right inverse of pullback along a continuous map `e : C(K,L)`. -/
def IsRegularExtensionOperator (e : C(K, L)) (T : C(K, ℝ) →L[ℝ] C(L, ℝ)) : Prop :=
  Positive T.toLinearMap ∧ T 1 = 1 ∧ Function.RightInverse T (compCLM ℝ ℝ e)

variable {π e : C(K, L)} {T : C(K, ℝ) →L[ℝ] C(L, ℝ)}

/-- If a continuous map from a compact space to a compact Hausdorff space
admits a regular averaging operator, then it is surjective. -/
theorem IsRegularAveragingOperator.surjective
    [CompactSpace K] [CompactSpace L] [T2Space L]
    (hT : IsRegularAveragingOperator π T) : Function.Surjective π :=
  fun y ↦ Classical.byContradiction fun hy ↦
    let ⟨f, hf, hfy, _⟩ := exists_continuous_zero_one_of_isClosed
      (isCompact_range π.continuous).isClosed (isClosed_singleton : IsClosed ({y} : Set L))
      (Set.disjoint_singleton_right.mpr hy)
    have hzero : compCLM ℝ ℝ π f = 0 := ContinuousMap.ext fun x ↦ hf ⟨x, rfl⟩
    have h : f = 0 := (hT.2.2 f).symm.trans ((congrArg T hzero).trans (map_zero T))
    zero_ne_one ((congrArg (fun g : C(L, ℝ) ↦ g y) h).symm.trans (hfy (Set.mem_singleton y)))

/-- If a continuous map from a compact Hausdorff space to a Hausdorff space admits
a regular extension operator, then it is an embedding. -/
theorem IsRegularExtensionOperator.isEmbedding [CompactSpace K] [T2Space K] [T2Space L]
    (hT : IsRegularExtensionOperator e T) : Topology.IsEmbedding e :=
  (e.continuous.isClosedEmbedding fun x y hxy ↦ Classical.byContradiction fun hne ↦
    let ⟨f, hf, hdiff⟩ := separatesPoints_continuous_of_t35Space hne
    let g : C(K, ℝ) := ⟨f, hf⟩
    have he (z : K) : T g (e z) = g z :=
      congrArg (fun u : C(K, ℝ) ↦ u z) (hT.2.2 g)
    hdiff ((he x).symm.trans ((congrArg (T g) hxy).trans (he y)))).isEmbedding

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

variable {M : Type*} [TopologicalSpace M] {S : C(L, ℝ) →L[ℝ] C(M, ℝ)}

/-- The composition of two regular averaging operators is a regular averaging operator
for the composite map. -/
theorem IsRegularAveragingOperator.comp {ρ : C(L, M)}
    (hS : IsRegularAveragingOperator ρ S) (hT : IsRegularAveragingOperator π T) :
    IsRegularAveragingOperator (ρ.comp π) (S.comp T) :=
  ⟨fun f hf ↦ hS.positive _ (hT.positive f hf),
    (congrArg S hT.map_one).trans hS.map_one, hT.2.2.comp hS.2.2⟩

/-- The composition of two regular extension operators is a regular extension operator
for the composite map. -/
theorem IsRegularExtensionOperator.comp {i : C(L, M)}
    (hS : IsRegularExtensionOperator i S) (hT : IsRegularExtensionOperator e T) :
    IsRegularExtensionOperator (i.comp e) (S.comp T) :=
  ⟨fun f hf ↦ hS.positive _ (hT.positive f hf),
    (congrArg S hT.map_one).trans hS.map_one, hT.2.2.comp hS.2.2⟩

/-- Pullback along any continuous map preserves nonnegative functions. -/
lemma positive_compCLM (π : C(K, L)) : Positive (compCLM ℝ ℝ π).toLinearMap :=
  fun _ hf ↦ ContinuousMap.le_def.mpr fun x ↦ ContinuousMap.le_def.mp hf (π x)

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

/-- A regular averaging operator makes the pullback along `π` a positive isometric
embedding with a positive contractive left inverse. -/
theorem IsRegularAveragingOperator.isPositiveContractiveRetract
    (hT : IsRegularAveragingOperator π T) :
    PositiveComplemented.IsPositiveContractiveRetract (compCLM ℝ ℝ π) :=
  have hπ := positive_compCLM π
  ⟨T, hπ, hT.positive, hT.2.2, norm_le_one_of_positive_of_map_one hπ rfl, hT.norm_le_one⟩

/-- A regular extension operator is a positive isometric embedding with the pullback
along `e` as a positive contractive left inverse. -/
theorem IsRegularExtensionOperator.isPositiveContractiveRetract
    (hT : IsRegularExtensionOperator e T) :
    PositiveComplemented.IsPositiveContractiveRetract T :=
  have he := positive_compCLM e
  ⟨compCLM ℝ ℝ e, hT.positive, he, hT.2.2, hT.norm_le_one,
    norm_le_one_of_positive_of_map_one he rfl⟩

end ContinuousMap
