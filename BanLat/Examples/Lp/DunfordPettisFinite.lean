/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.Examples.Lp.ComplementedEll1
import BanLat.Preliminaries.WeakCompactSequences

/-!
# Finite-measure Dunford–Pettis equivalences

Let `μ` be a finite measure and let `F` be a norm-bounded subset of real
`L¹(μ)`. The theorem `MeasureTheory.Lp.dunford_pettis_finite` gives seven
equivalent conditions on `F`.

* `F` is relatively weakly compact.
* `F` is equi-integrable.
* `F` is almost order bounded.
* `F` contains no sequence equivalent to the canonical basis of `ℓ¹`.
* `F` contains no sequence equivalent to the canonical basis of `ℓ¹` whose
  closed linear span is complemented in `L¹(μ)`.
* For every pairwise disjoint sequence `(Aₙ)` of measurable sets,
  `∫ x in Aₙ, |f(x)| ∂μ` tends to zero uniformly for `f ∈ F`.
* For every norm-bounded, pairwise disjoint sequence `(gₙ)` of nonnegative
  elements of `L∞(μ)`, `∫ x, f(x) * gₙ(x) ∂μ` tends to zero uniformly
  for `f ∈ F`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology lp

namespace MeasureTheory.Lp

/-- **Dunford–Pettis theorem for finite measures.** Let `μ` be a finite
measure and let `F` be a norm-bounded subset of real `L¹(μ)`.
The following conditions are equivalent.

* (i) `F` is relatively weakly compact.
* (ii) `F` is equi-integrable.
* (iii) `F` is almost order bounded.
* (iv) `F` contains no sequence equivalent to the canonical basis of `ℓ¹`.
* (v) `F` contains no sequence equivalent to the canonical basis of `ℓ¹`
  whose closed linear span is complemented in `L¹(μ)`.
* (vi) For every pairwise disjoint sequence `(Aₙ)` of measurable sets,
  `∫ x in Aₙ, |f(x)| ∂μ` tends to zero uniformly for `f ∈ F`.
* (vii) For every norm-bounded, pairwise disjoint sequence `(gₙ)` of nonnegative
  elements of `L∞(μ)`, `∫ x, f(x) * gₙ(x) ∂μ` tends to zero uniformly
  for `f ∈ F`. -/
theorem dunford_pettis_finite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {F : Set (Lp ℝ 1 μ)}
    (hbounded : Bornology.IsBounded F) :
    List.TFAE [
      IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' F)),
      UnifIntegrable (fun f : F ↦ ⇑f.1) 1 μ,
      AlmostOrderBounded F,
      (¬ ∃ f : ℕ → Lp ℝ 1 μ, (∀ n, f n ∈ F) ∧
        ∃ e : ℓ¹(ℕ, ℝ) ≃L[ℝ] (Submodule.span ℝ (Set.range f)).topologicalClosure,
          ∀ n : ℕ, (e (lp.single 1 n (1 : ℝ)) : Lp ℝ 1 μ) = f n),
      (¬ ∃ f : ℕ → Lp ℝ 1 μ, (∀ n, f n ∈ F) ∧
        ∃ e : ℓ¹(ℕ, ℝ) ≃L[ℝ] (Submodule.span ℝ (Set.range f)).topologicalClosure,
          (∀ n : ℕ, (e (lp.single 1 n (1 : ℝ)) : Lp ℝ 1 μ) = f n) ∧
          (Submodule.span ℝ (Set.range f)).topologicalClosure.ClosedComplemented),
      (∀ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) →
        Pairwise (fun i j ↦ Disjoint (s i) (s j)) →
        TendstoUniformly (fun n (f : F) ↦ ∫ a in s n, ‖f.1 a‖ ∂μ) (fun _ ↦ 0) atTop),
      (∀ g : ℕ → Lp ℝ ∞ μ, Bornology.IsBounded (Set.range g) →
        (∀ n, 0 ≤ g n) → Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) →
        TendstoUniformly
          (fun n (f : F) ↦ (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (g n) f.1)
          (fun _ ↦ 0) atTop)] := by
  tfae_have 1 → 2 := unifIntegrable_of_isCompact_closure
  tfae_have 2 → 1 := isCompact_closure_of_unifIntegrable hbounded
  tfae_have 3 ↔ 2 := almostOrderBounded_iff_unifIntegrable hbounded
  tfae_have 1 → 4 := WeakSpace.not_exists_l1_sequence_of_isCompact_closure
  tfae_have 4 → 5 := by
    rintro h ⟨f, hf, e, he, _⟩
    exact h ⟨f, hf, e, he⟩
  tfae_have 5 → 2 := by
    intro h
    by_contra hF
    exact h (exists_complemented_l1_sequence_of_not_unifIntegrable hbounded hF)
  tfae_have 2 → 6 := fun h _ hs hd ↦ tendstoUniformly_setIntegral_norm_of_disjoint h hs hd
  tfae_have 6 → 2 := unifIntegrable_of_disjoint_set_test hbounded
  tfae_have 6 → 7 := fun h _ hb _ hd ↦ tendstoUniformly_pairing_of_disjoint_set_test h hb hd
  tfae_have 7 → 6 := fun h _ hs hd ↦
    tendstoUniformly_setIntegral_norm_of_positive_pairing_test h hs hd
  tfae_finish

end MeasureTheory.Lp
