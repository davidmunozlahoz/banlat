/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.Examples.Lp.Basic

/-!
# Lattice disjointness in real `Lp`

Two elements `f` and `g` of real `Lᵖ(μ)` are lattice disjoint if and only if
for `μ`-almost every `x`, at least one of `f(x)` and `g(x)` is zero.

For a pairwise lattice-disjoint sequence `(fₙ)` in real `Lᵖ(μ)`, the theorem
`MeasureTheory.Lp.exists_pairwise_disjoint_supports` gives pairwise disjoint
measurable sets `(Aₙ)` such that each `fₙ` vanishes `μ`-almost everywhere
outside `Aₙ`.
-/

open MeasureTheory Filter

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ENNReal}

/-- Let `f` and `g` be elements of real `Lᵖ(μ)`. Then `f` and `g` are lattice
disjoint if and only if `f(x) = 0` or `g(x) = 0` for `μ`-almost every `x`,
where `f(x)` and `g(x)` are evaluated using representatives. -/
theorem isVLDisjoint_iff_ae {f g : Lp ℝ p μ} :
    IsVLDisjoint f g ↔ ∀ᵐ a ∂μ, f a = 0 ∨ g a = 0 := by
  change |f| ⊓ |g| = 0 ↔ _
  rw [eq_zero_iff_ae_eq_zero]
  apply Filter.eventually_congr
  filter_upwards [coeFn_inf |f| |g|, coeFn_abs f, coeFn_abs g] with a hinf hf hg
  rw [hinf]
  change min ((|f| : Lp ℝ p μ) a) ((|g| : Lp ℝ p μ) a) = 0 ↔ _
  rw [hf, hg]
  constructor
  · intro h
    rcases le_total |f a| |g a| with hle | hle
    · exact Or.inl (abs_eq_zero.mp ((min_eq_left hle).symm.trans h))
    · exact Or.inr (abs_eq_zero.mp ((min_eq_right hle).symm.trans h))
  · rintro (hf | hg)
    · simp [hf]
    · simp [hg]

/-- Let `(fₙ)` be a pairwise lattice-disjoint sequence in real `Lᵖ(μ)`.
There is a measurable set `A` with `μ(Aᶜ) = 0` such that, for every `x ∈ A`
and every pair of distinct indices `i` and `j`, we have
`fᵢ(x) = 0` or `fⱼ(x) = 0`. -/
private lemma exists_common_disjoint_set {f : ℕ → Lp ℝ p μ}
    (hdisj : Pairwise (fun i j ↦ IsVLDisjoint (f i) (f j))) :
    ∃ s : Set α, MeasurableSet s ∧ (∀ᵐ a ∂μ, a ∈ s) ∧
      ∀ a ∈ s, ∀ i j : ℕ, i ≠ j → f i a = 0 ∨ f j a = 0 := by
  let s : Set α := ⋂ i : ℕ, ⋂ j : ℕ, {a | i = j ∨ f i a = 0 ∨ f j a = 0}
  have hs : MeasurableSet s := by
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    by_cases hij : i = j
    · simp only [hij, true_or, Set.ofPred_true]
      exact MeasurableSet.univ
    · simpa only [hij, false_or, Set.ofPred_or] using
        (measurableSet_eq_fun (Lp.stronglyMeasurable (f i)).measurable measurable_const).union
          (measurableSet_eq_fun (Lp.stronglyMeasurable (f j)).measurable measurable_const)
  have hpairs (i j : ℕ) : ∀ᵐ a ∂μ, i = j ∨ f i a = 0 ∨ f j a = 0 := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ ↦ Or.inl hij
    · exact (isVLDisjoint_iff_ae.mp (hdisj hij)).mono fun _ ha ↦ Or.inr ha
  refine ⟨s, hs, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hpairs i))] with a ha
    exact Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mpr fun j ↦ ha i j
  · intro a ha i j hij
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp ha i) j).resolve_left hij

/-- Let `(fₙ)` be a pairwise lattice-disjoint sequence in real `Lᵖ(μ)`.
Then there are pairwise disjoint measurable sets `(Aₙ)` such that, for every
`n`, `fₙ` vanishes `μ`-almost everywhere outside `Aₙ`. Equivalently,
`fₙ = fₙ · 1_{Aₙ}` `μ`-almost everywhere. -/
theorem exists_pairwise_disjoint_supports {f : ℕ → Lp ℝ p μ}
    (hdisj : Pairwise (fun i j ↦ IsVLDisjoint (f i) (f j))) :
    ∃ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) ∧
      Pairwise (fun i j ↦ Disjoint (s i) (s j)) ∧
      ∀ n, ⇑(f n) =ᵐ[μ] (s n).indicator (⇑(f n)) := by
  obtain ⟨common, hmeas, hfull, hpoint⟩ := exists_common_disjoint_set hdisj
  let s : ℕ → Set α := fun n ↦ common ∩ Function.support (⇑(f n))
  refine ⟨s, fun n ↦ hmeas.inter
    (measurableSet_support (Lp.stronglyMeasurable (f n)).measurable), ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun a hai haj ↦ ?_
    rcases hpoint a hai.1 i j hij with hi | hj
    · exact hai.2 hi
    · exact haj.2 hj
  · intro n
    filter_upwards [hfull] with a ha
    by_cases hzero : f n a = 0
    · rw [Set.indicator_of_notMem (s := s n) (fun h ↦ h.2 hzero), hzero]
    · exact (Set.indicator_of_mem (s := s n) ⟨ha, hzero⟩ _).symm

end MeasureTheory.Lp
