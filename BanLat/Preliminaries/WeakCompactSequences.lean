/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.Examples.Ellp.Schur
import BanLat.Preliminaries.EberleinSmulian
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Weak convergence in subspaces and weak compactness

Let `Y` be a linear subspace of a real normed space `X`. The weak topology
on `Y` agrees with the topology it inherits from the weak topology on `X`.
If `Y` is norm-closed in `X`, its inclusion is a closed embedding for the
weak topologies.

The theorem `WeakSpace.not_exists_l1_sequence_of_isCompact_closure` shows
that a relatively weakly compact subset of a real normed space contains no
sequence equivalent to the canonical basis of real `ℓ¹`.
-/

open Filter
open scoped Topology ENNReal lp

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `S` be a linear subspace of a real normed space `E`, let `l` be a
filter on `ι`, let `f : ι → S`, and let `x ∈ S`. Then `f` converges weakly
to `x` along `l` in `S` if and only if `f`, viewed as a family in `E`,
converges weakly to `x` along `l` in `E`. -/
theorem tendsto_toWeakSpace_iff (S : Submodule ℝ E) {ι : Type*} {l : Filter ι}
    {u : ι → S} {x : S} :
    Tendsto (fun i ↦ toWeakSpace ℝ S (u i)) l (𝓝 (toWeakSpace ℝ S x)) ↔
      Tendsto (fun i ↦ toWeakSpace ℝ E (u i : E)) l (𝓝 (toWeakSpace ℝ E (x : E))) := by
  constructor
  · intro h
    exact (WeakSpace.map S.subtypeL).continuous.tendsto _ |>.comp h
  · intro h
    apply (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ S).flip
      (separatingDual_iff_injective.mp inferInstance)).mpr
    intro φ
    obtain ⟨ψ, hψ, _⟩ := exists_extension_norm_eq S φ
    have hlim := (WeakBilin.eval_continuous (topDualPairing ℝ E).flip ψ).tendsto _ |>.comp h
    change Tendsto (fun i ↦ φ (u i)) l (𝓝 (φ x))
    change Tendsto (fun i ↦ ψ (u i : E)) l (𝓝 (ψ (x : E))) at hlim
    simpa only [hψ] using hlim

/-- Let `S` be a norm-closed linear subspace of a real normed space `E`.
Equip `S` and `E` with their weak topologies. Then the inclusion `S → E`
is a topological embedding with weakly closed image. -/
theorem isClosedEmbedding_weakSpace_subtype (S : Submodule ℝ E)
    (hS : IsClosed (S : Set E)) :
    Topology.IsClosedEmbedding (WeakSpace.map S.subtypeL) := by
  refine ⟨⟨Topology.isInducing_iff_nhds.mpr (fun x ↦ ?_), ?_⟩, ?_⟩
  · apply le_antisymm ((WeakSpace.map S.subtypeL).continuous.tendsto x).le_comap
    have h := S.tendsto_toWeakSpace_iff.mpr
      (tendsto_comap : Tendsto (WeakSpace.map S.subtypeL)
        (Filter.comap (WeakSpace.map S.subtypeL) (𝓝 (WeakSpace.map S.subtypeL x)))
        (𝓝 (WeakSpace.map S.subtypeL x)))
    exact h
  · intro x y h
    exact Subtype.ext h
  · have heq : Set.range (WeakSpace.map S.subtypeL) =
        toWeakSpace ℝ E '' (S : Set E) := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨((toWeakSpace ℝ S).symm y : E), ((toWeakSpace ℝ S).symm y).property, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨toWeakSpace ℝ S ⟨y, hy⟩, rfl⟩
    have hclosure := S.convex.toWeakSpace_closure ℝ
    rw [hS.closure_eq] at hclosure
    rw [heq, hclosure]
    exact isClosed_closure

/-- Let `S` be a norm-closed linear subspace of a real normed space `E`,
and let `F` be a subset of `S`. Then `F` is relatively weakly compact in `S`
if and only if its image under the inclusion `S → E` is relatively weakly
compact in `E`. -/
theorem isCompact_weakClosure_subtype_image_iff (S : Submodule ℝ E)
    (hS : IsClosed (S : Set E)) (F : Set S) :
    IsCompact (closure (toWeakSpace ℝ E '' (Subtype.val '' F))) ↔
      IsCompact (closure (toWeakSpace ℝ S '' F)) := by
  have h := S.isClosedEmbedding_weakSpace_subtype hS
  have himage : toWeakSpace ℝ E '' (Subtype.val '' F) =
      WeakSpace.map S.subtypeL '' (toWeakSpace ℝ S '' F) := by
    simp only [Set.image_image]
    rfl
  rw [himage, h.isClosedMap.closure_image_eq_of_continuous h.continuous]
  exact h.isEmbedding.isCompact_iff.symm

end Submodule

/-- Let `E` and `F` be real normed spaces, and let `U : E → F` be a bounded
linear bijection with bounded inverse. For every subset `A` of `E`, the set
`A` is relatively weakly compact in `E` if and only if `U '' A` is relatively
weakly compact in `F`. -/
theorem ContinuousLinearEquiv.isCompact_weakClosure_image_iff
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : E ≃L[ℝ] G) (F : Set E) :
    IsCompact (closure (toWeakSpace ℝ G '' (e '' F))) ↔
      IsCompact (closure (toWeakSpace ℝ E '' F)) := by
  let h : WeakSpace ℝ E ≃ₜ WeakSpace ℝ G :=
    { toEquiv := ((toWeakSpace ℝ E).symm.toEquiv.trans e.toEquiv).trans
        (toWeakSpace ℝ G).toEquiv
      continuous_toFun := (WeakSpace.map e.toContinuousLinearMap).continuous
      continuous_invFun := (WeakSpace.map e.symm.toContinuousLinearMap).continuous }
  have himage : toWeakSpace ℝ G '' (e '' F) = h '' (toWeakSpace ℝ E '' F) := by
    simp only [Set.image_image]
    rfl
  rw [himage, ← h.image_closure]
  exact h.isEmbedding.isCompact_iff.symm

namespace WeakSpace

/-- Let `eₙ` be the `n`-th canonical unit vector of real `ℓ¹`. For every
strictly increasing map `k : ℕ → ℕ`, the sequence `(e_{k(n)})` has no limit
in the `ℓ¹` norm. -/
private lemma not_tendsto_single_subseq {subseq : ℕ → ℕ} (hsubseq : StrictMono subseq)
    (a : ℓ¹(ℕ, ℝ)) :
    ¬ Tendsto (fun n ↦ (lp.single 1 (subseq n) (1 : ℝ) : ℓ¹(ℕ, ℝ))) atTop (𝓝 a) := by
  intro h
  obtain ⟨start, hstart⟩ := Metric.cauchySeq_iff.mp h.cauchySeq 1 zero_lt_one
  have hnear := hstart start le_rfl (start + 1) (Nat.le_succ start)
  have hne : subseq start ≠ subseq (start + 1) := (hsubseq (Nat.lt_succ_self start)).ne
  have hbound := lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    ((lp.single 1 (subseq start) (1 : ℝ) : ℓ¹(ℕ, ℝ)) -
      lp.single 1 (subseq (start + 1)) (1 : ℝ)) (subseq start)
  simp only [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self,
    lp.single_apply_ne _ _ _ hne, sub_zero, norm_one] at hbound
  exact (not_lt_of_ge hbound) (by simpa only [dist_eq_norm] using hnear)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Let `S` be a norm-closed linear subspace of a real normed space `E`, and
let `U : ℓ¹ → S` be a bounded linear bijection with bounded inverse.
If a sequence `(xₙ)` in `S` converges weakly in `E` to `x`, then `x ∈ S`
and `(U⁻¹ xₙ)` converges to `U⁻¹ x` in the `ℓ¹` norm. -/
private lemma exists_tendsto_inverse_of_weak_tendsto (S : Submodule ℝ E)
    (hS : IsClosed (S : Set E)) (e : ℓ¹(ℕ, ℝ) ≃L[ℝ] S)
    {u : ℕ → S} {a : WeakSpace ℝ E}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u n : E)) atTop (𝓝 a)) :
    ∃ b : ℓ¹(ℕ, ℝ), Tendsto (fun n ↦ e.symm (u n)) atTop (𝓝 b) := by
  have hclosed : IsClosed (toWeakSpace ℝ E '' (S : Set E)) := by
    have heq := S.convex.toWeakSpace_closure ℝ
    rw [hS.closure_eq] at heq
    rw [heq]
    exact isClosed_closure
  obtain ⟨x, hx, rfl⟩ := hclosed.mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ ⟨(u n : E), (u n).property, rfl⟩)
  have hsub : Tendsto (fun n ↦ toWeakSpace ℝ S (u n)) atTop
      (𝓝 (toWeakSpace ℝ S ⟨x, hx⟩)) := S.tendsto_toWeakSpace_iff.mpr hlim
  have hinverse := (WeakSpace.map e.symm.toContinuousLinearMap).continuous.tendsto
    (toWeakSpace ℝ S ⟨x, hx⟩) |>.comp hsub
  exact ⟨e.symm ⟨x, hx⟩, lp.tendsto_l1_of_weak_tendsto hinverse⟩

/-- Let `F` be a relatively weakly compact subset of a real normed space `E`.
Then there is no sequence `(xₙ)` in `F` equivalent to the canonical basis
of real `ℓ¹`. -/
theorem not_exists_l1_sequence_of_isCompact_closure {F : Set E}
    (hF : IsCompact (closure (toWeakSpace ℝ E '' F))) :
    ¬ ∃ f : ℕ → E, (∀ n, f n ∈ F) ∧
      ∃ e : ℓ¹(ℕ, ℝ) ≃L[ℝ] (Submodule.span ℝ (Set.range f)).topologicalClosure,
        ∀ n : ℕ, (e (lp.single 1 n (1 : ℝ)) : E) = f n := by
  rintro ⟨f, hf, e, he⟩
  obtain ⟨a, _, subseq, hsubseq, hlim⟩ := (isCompact_iff_isSeqCompact.mp hF)
    (fun n ↦ subset_closure (Set.mem_image_of_mem _ (hf n)))
  have hlim' : Tendsto (fun n ↦ toWeakSpace ℝ E
      (e (lp.single 1 (subseq n) (1 : ℝ)) : E)) atTop (𝓝 a) := by
    simpa only [Function.comp_def, he] using hlim
  obtain ⟨b, hb⟩ := exists_tendsto_inverse_of_weak_tendsto
    (Submodule.span ℝ (Set.range f)).topologicalClosure
    (Submodule.span ℝ (Set.range f)).isClosed_topologicalClosure e hlim'
  apply not_tendsto_single_subseq hsubseq b
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hb

end WeakSpace
