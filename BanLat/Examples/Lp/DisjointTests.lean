/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.Examples.Lp.AlmostOrderBounded
import BanLat.Examples.Lp.Disjoint
import BanLat.Examples.Lp.DunfordPettis
import BanLat.Examples.Lp.SubsequenceSplitting
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Disjoint-set tests in real `L¹`

Let `μ` be a measure and let `F` be a subset of real `L¹(μ)`.
The following two conditions on `F` are equivalent.

* For every pairwise disjoint sequence `(Aₙ)` of measurable sets,
  `∫ x in Aₙ, |f(x)| ∂μ` tends to zero uniformly for `f ∈ F`.
* For every norm-bounded, pairwise lattice-disjoint sequence `(gₙ)` of
  nonnegative elements of `L∞(μ)`, `∫ x, f(x) * gₙ(x) ∂μ` tends to zero
  uniformly for `f ∈ F`.

If `μ` is finite and `F` is norm-bounded, these conditions are also
equivalent to equi-integrability of `F`.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Let `μ` be a finite measure and let `F` be an equi-integrable family in
real `L¹(μ)`. For every pairwise disjoint sequence `(Aₙ)` of measurable sets,
`∫ x in Aₙ, |f(x)| ∂μ` tends to zero as `n → ∞`, uniformly for `f ∈ F`. -/
theorem tendstoUniformly_setIntegral_norm_of_disjoint [IsFiniteMeasure μ]
    {F : Set (Lp ℝ 1 μ)} (hF : UnifIntegrable (fun f : F ↦ ⇑f.1) 1 μ)
    {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) :
    TendstoUniformly (fun n (f : F) ↦ ∫ a in s n, ‖f.1 a‖ ∂μ) (fun _ ↦ 0) atTop := by
  have htail := tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint (μ := μ)
    (fun n ↦ (hs n).nullMeasurableSet) hd
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hsmall⟩ := unifIntegrable_iff.mp hF
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  filter_upwards [(tendsto_order.mp htail).2 δ hδ] with n hn
  intro f
  have hμs : μ (s n) ≤ δ := (measure_mono
    (Set.subset_iUnion₂_of_subset n le_rfl (Set.Subset.refl _))).trans hn.le
  have hnorm := hsmall f (s n) hμs
  have hint := (memLp_one_iff_integrable.mp (Lp.memLp f.1)).integrableOn (s := s n)
  rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f.1).restrict,
    ← ofReal_integral_norm_eq_lintegral_enorm hint] at hnorm
  have hle := (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hnorm
  have hnonneg : 0 ≤ ∫ a in s n, ‖f.1 a‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hle.trans_lt (half_lt_self hε)

/-- Let `μ` be a measure, let `A` be a measurable set, and let `g ∈ L∞(μ)`
be real-valued with `‖g‖∞ ≤ C`. If `g = 0` `μ`-almost everywhere outside `A`,
then for every real `f ∈ L¹(μ)`,
`|∫ x, f(x) * g(x) ∂μ| ≤ C * ∫ x in A, |f(x)| ∂μ`. -/
private lemma norm_pairing_le_mul_setIntegral {s : Set α} (hs : MeasurableSet s)
    (g : Lp ℝ ∞ μ) (hg : ⇑g =ᵐ[μ] s.indicator (⇑g))
    {C : ℝ} (hC : 0 < C) (hbound : ‖g‖ ≤ C) (f : Lp ℝ 1 μ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 g f‖ ≤
      C * ∫ a in s, ‖f a‖ ∂μ := by
  have hnormalized : ∀ᵐ a ∂μ,
      ‖(C⁻¹ • g : Lp ℝ ∞ μ) a‖ ≤ s.indicator (fun _ ↦ (1 : ℝ)) a := by
    filter_upwards [coeFn_smul C⁻¹ g, hg, ae_le_lpNorm_exponent_top (Lp.memLp g)]
      with a ha hsupport hnorm
    rw [ha, Pi.smul_apply, _root_.norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hC)]
    by_cases has : a ∈ s
    · rw [Set.indicator_of_mem has]
      exact (mul_le_mul_of_nonneg_left (hnorm.trans hbound) (inv_nonneg.mpr hC.le)).trans
        (by rw [inv_mul_cancel₀ hC.ne'])
    · rw [Set.indicator_of_notMem has] at hsupport ⊢
      simp [hsupport]
  have h := norm_signed_pairing_le hs (C⁻¹ • g) hnormalized f
  rw [map_smul, smul_apply, _root_.norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hC)] at h
  exact (inv_mul_le_iff₀ hC).mp h

/-- Let `μ` be a measure and let `F` be a subset of real `L¹(μ)`. Suppose that
for every pairwise disjoint sequence `(Aₙ)` of measurable sets,
`∫ x in Aₙ, |f(x)| ∂μ` tends to zero uniformly for `f ∈ F`. Then for every
norm-bounded, pairwise lattice-disjoint sequence `(gₙ)` in real `L∞(μ)`,
`∫ x, f(x) * gₙ(x) ∂μ` tends to zero uniformly for `f ∈ F` as `n → ∞`. -/
theorem tendstoUniformly_pairing_of_disjoint_set_test {F : Set (Lp ℝ 1 μ)}
    (hF : ∀ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) →
      Pairwise (fun i j ↦ Disjoint (s i) (s j)) →
      TendstoUniformly (fun n (f : F) ↦ ∫ a in s n, ‖f.1 a‖ ∂μ) (fun _ ↦ 0) atTop)
    {g : ℕ → Lp ℝ ∞ μ} (hbounded : Bornology.IsBounded (Set.range g))
    (hdisj : Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j))) :
    TendstoUniformly
      (fun n (f : F) ↦ (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (g n) f.1)
      (fun _ ↦ 0) atTop := by
  obtain ⟨s, hs, hd, hsupport⟩ := exists_pairwise_disjoint_supports hdisj
  obtain ⟨C, hC, hbound⟩ := hbounded.exists_pos_norm_le
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (hF s hs hd) (ε / C) (div_pos hε hC)]
    with n hn
  intro f
  have hsmall : (∫ a in s n, ‖f.1 a‖ ∂μ) < ε / C := by
    have hnonneg : 0 ≤ ∫ a in s n, ‖f.1 a‖ ∂μ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hnear := hn f
    rw [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hnear
    exact hnear
  rw [dist_zero_left]
  refine (norm_pairing_le_mul_setIntegral (hs n) (g n) (hsupport n) hC
    (hbound _ (Set.mem_range_self n)) f.1).trans_lt ?_
  have hmul := mul_lt_mul_of_pos_left hsmall hC
  rwa [mul_comm C (ε / C), div_mul_cancel₀ ε hC.ne'] at hmul

/-- Let `μ` be a measure and let `F` be a subset of real `L¹(μ)`. Suppose that
`∫ x, f(x) * gₙ(x) ∂μ` tends to zero uniformly for `f ∈ F` as `n → ∞`
whenever `(gₙ)` is a norm-bounded, pairwise lattice-disjoint sequence of
nonnegative elements of real `L∞(μ)`. Then the same uniform convergence holds
for every norm-bounded, pairwise lattice-disjoint sequence in real `L∞(μ)`. -/
private lemma pairing_test_of_positive_pairing_test {F : Set (Lp ℝ 1 μ)}
    (hF : ∀ g : ℕ → Lp ℝ ∞ μ, Bornology.IsBounded (Set.range g) →
      (∀ n, 0 ≤ g n) → Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) →
      TendstoUniformly
        (fun n (f : F) ↦ (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (g n) f.1)
        (fun _ ↦ 0) atTop)
    {g : ℕ → Lp ℝ ∞ μ} (hbounded : Bornology.IsBounded (Set.range g))
    (hdisj : Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j))) :
    TendstoUniformly
      (fun n (f : F) ↦ (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (g n) f.1)
      (fun _ ↦ 0) atTop := by
  have hparts (u : ℕ → Lp ℝ ∞ μ) (hpos : ∀ n, 0 ≤ u n)
      (hdom : ∀ n, |u n| ≤ |g n|) :
      TendstoUniformly
        (fun n (f : F) ↦ (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (u n) f.1)
        (fun _ ↦ 0) atTop := by
    obtain ⟨C, hbound⟩ := hbounded.exists_norm_le
    have hub : Bornology.IsBounded (Set.range u) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (norm_le_norm_of_abs_le_abs (hdom n)).trans (hbound _ (Set.mem_range_self n))
    exact hF u hub hpos fun i j hij ↦
      ((hdisj hij).mono_left (hdom i)).mono_right (hdom j)
  have hp := hparts (fun n ↦ (g n)⁺) (fun n ↦ posPart_nonneg (g n))
    (fun n ↦ by rw [abs_of_nonneg (posPart_nonneg _)]; exact posPart_le_abs _)
  have hn := hparts (fun n ↦ (g n)⁻) (fun n ↦ negPart_nonneg (g n))
    (fun n ↦ by rw [abs_of_nonneg (negPart_nonneg _)]; exact negPart_le_abs _)
  have heq (n : ℕ) (f : F) :
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (g n) f.1 =
        (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 ((g n)⁺) f.1 -
          (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 ((g n)⁻) f.1 := by
    rw [← sub_apply, ← map_sub, posPart_sub_negPart]
  have h := hp.sub hn
  change TendstoUniformly
    (fun n (f : F) ↦
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 ((g n)⁺) f.1 -
        (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 ((g n)⁻) f.1)
    (fun _ : F ↦ (0 : ℝ) - 0) atTop at h
  simpa only [← heq, sub_zero] using h

/-- Let `(fₙ)` be a sequence in real `L¹(μ)` and let `(Aₙ)` be a pairwise
disjoint sequence of measurable sets. Then there is a norm-bounded, pairwise
lattice-disjoint sequence `(gₙ)` in real `L∞(μ)` such that, for every `n`,
`∫ x, fₙ(x) * gₙ(x) ∂μ = ∫ x in Aₙ, |fₙ(x)| ∂μ`. -/
private lemma exists_disjoint_signed_pairings (f : ℕ → Lp ℝ 1 μ)
    {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) :
    ∃ g : ℕ → Lp ℝ ∞ μ, Bornology.IsBounded (Set.range g) ∧
      Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) ∧
      ∀ n, (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (g n) (f n) =
        ∫ a in s n, ‖f n a‖ ∂μ := by
  choose g hg heq using fun n ↦ exists_signed_indicator (f n) (hs n)
  have hnorm (n : ℕ) : ‖g n‖ ≤ 1 := by
    have hpoint : ∀ᵐ a ∂μ, ‖g n a‖ ≤ 1 := (hg n).mono fun a ha ↦ by
      by_cases has : a ∈ s n
      · simpa only [Set.indicator_of_mem has] using ha
      · exact (ha.trans_eq (Set.indicator_of_notMem has _)).trans zero_le_one
    rw [norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable (g n))]
    simpa only [ENNReal.toReal_ofReal zero_le_one] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hpoint)
  have hzero (n : ℕ) : ∀ᵐ a ∂μ, a ∉ s n → g n a = 0 := by
    filter_upwards [hg n] with a ha has
    rw [Set.indicator_of_notMem has] at ha
    exact norm_eq_zero.mp (le_antisymm ha (norm_nonneg _))
  refine ⟨g, isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hnorm n
  · intro i j hij
    apply isVLDisjoint_iff_ae.mpr
    filter_upwards [hzero i, hzero j] with a hi hj
    by_cases hai : a ∈ s i
    · exact Or.inr (hj fun haj ↦ Set.disjoint_left.mp (hd hij) hai haj)
    · exact Or.inl (hi hai)
  · intro n
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    exact (integral_congr_ae (heq n)).trans (integral_indicator (hs n))

/-- Let `μ` be a measure and let `F` be a subset of real `L¹(μ)`. Suppose that
for every norm-bounded, pairwise lattice-disjoint sequence `(gₙ)` in real
`L∞(μ)`, `∫ x, f(x) * gₙ(x) ∂μ` tends to zero uniformly for `f ∈ F`.
Then for every pairwise disjoint sequence `(Aₙ)` of measurable sets and every
`ε > 0`, there is an index `N` such that `∫ x in Aₙ, |f(x)| ∂μ < ε` for every
`n ≥ N` and every `f ∈ F`. -/
private lemma eventually_setIntegral_norm_lt_of_pairing_test {F : Set (Lp ℝ 1 μ)}
    (hF : ∀ g : ℕ → Lp ℝ ∞ μ, Bornology.IsBounded (Set.range g) →
      Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) →
      TendstoUniformly
        (fun n (f : F) ↦ (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (g n) f.1)
        (fun _ ↦ 0) atTop)
    {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : F, (∫ a in s n, ‖f.1 a‖ ∂μ) < ε := by
  classical
  by_cases hne : Nonempty F
  · let default : F := Classical.choice hne
    let bad (n : ℕ) := ∃ f : F, ε ≤ ∫ a in s n, ‖f.1 a‖ ∂μ
    let selected (n : ℕ) : F := if h : bad n then h.choose else default
    obtain ⟨g, hbounded, hdisj, hpair⟩ :=
      exists_disjoint_signed_pairings (fun n ↦ (selected n).1) hs hd
    filter_upwards [Metric.tendstoUniformly_iff.mp (hF g hbounded hdisj) ε hε] with n hn
    intro f
    by_contra hnot
    have hbad : bad n := ⟨f, le_of_not_gt hnot⟩
    have hlarge : ε ≤ ∫ a in s n, ‖(selected n).1 a‖ ∂μ := by
      dsimp only [selected]
      rw [dite_eq_left hbad]
      exact hbad.choose_spec
    have hsmall := hn (selected n)
    rw [dist_zero_left, hpair n, Real.norm_eq_abs] at hsmall
    exact (not_lt_of_ge hlarge) ((le_abs_self _).trans_lt hsmall)
  · have : IsEmpty F := ⟨fun f ↦ hne ⟨f⟩⟩
    exact Eventually.of_forall fun _ f ↦ isEmptyElim f

/-- Let `μ` be a measure and let `F` be a subset of real `L¹(μ)`. Suppose that
for every norm-bounded, pairwise lattice-disjoint sequence `(gₙ)` of
nonnegative elements of real `L∞(μ)`, `∫ x, f(x) * gₙ(x) ∂μ` tends to zero
uniformly for `f ∈ F`. Then for every pairwise disjoint sequence `(Aₙ)` of
measurable sets, `∫ x in Aₙ, |f(x)| ∂μ` tends to zero uniformly for `f ∈ F`. -/
theorem tendstoUniformly_setIntegral_norm_of_positive_pairing_test
    {F : Set (Lp ℝ 1 μ)}
    (hF : ∀ g : ℕ → Lp ℝ ∞ μ, Bornology.IsBounded (Set.range g) →
      (∀ n, 0 ≤ g n) → Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) →
      TendstoUniformly
        (fun n (f : F) ↦ (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (g n) f.1)
        (fun _ ↦ 0) atTop)
    {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j))) :
    TendstoUniformly (fun n (f : F) ↦ ∫ a in s n, ‖f.1 a‖ ∂μ) (fun _ ↦ 0) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_setIntegral_norm_lt_of_pairing_test
    (fun _ hbounded hdisj ↦ pairing_test_of_positive_pairing_test hF hbounded hdisj)
    hs hd hε] with n hn
  intro f
  have hnonneg : 0 ≤ ∫ a in s n, ‖f.1 a‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact hn f

/-- Let `f`, `g`, and `h` belong to real `L¹(μ)`, with `f = g + h` and `g`
and `h` lattice disjoint. If `A` is a measurable set and `g` vanishes
`μ`-almost everywhere outside `A`, then `‖g‖₁ ≤ ∫ x in A, |f(x)| ∂μ`. -/
theorem norm_fragment_le_setIntegral {f g h : Lp ℝ 1 μ}
    (hdecomp : f = g + h) (hdisj : IsVLDisjoint g h)
    {s : Set α} (hs : MeasurableSet s) (hsupport : ⇑g =ᵐ[μ] s.indicator (⇑g)) :
    ‖g‖ ≤ ∫ a in s, ‖f a‖ ∂μ := by
  have hle : |g| ≤ |f| := by
    rw [hdecomp, abs_add_of_isVLDisjoint hdisj]
    exact le_add_of_nonneg_right (abs_nonneg h)
  have hnorm : ∀ᵐ a ∂μ, ‖g a‖ ≤ ‖f a‖ := by
    filter_upwards [(coeFn_le _ _).mpr hle, coeFn_abs g, coeFn_abs f] with a ha hg hf
    simpa only [hg, hf, Real.norm_eq_abs] using ha
  calc
    ‖g‖ = ∫ a, ‖g a‖ ∂μ := L1.norm_eq_integral_norm g
    _ = ∫ a, s.indicator (fun a ↦ ‖g a‖) a ∂μ := by
      apply integral_congr_ae
      exact hsupport.mono fun a ha ↦ by
        simpa only [norm_indicator_eq_indicator_norm] using congrArg (fun x : ℝ ↦ ‖x‖) ha
    _ = ∫ a in s, ‖g a‖ ∂μ := integral_indicator hs
    _ ≤ ∫ a in s, ‖f a‖ ∂μ := integral_mono_ae
      (memLp_one_iff_integrable.mp (Lp.memLp g)).norm.integrableOn
      (memLp_one_iff_integrable.mp (Lp.memLp f)).norm.integrableOn
      (hnorm.filter_mono ae_restrict_le)

/-- Let `μ` be a finite measure and let `F` be a subset of real `L¹(μ)`.
If `F` is not equi-integrable, there exists `ε > 0` such that for every
threshold `M ≥ 0`, some `f ∈ F` satisfies
`∫ x in {x | |f(x)| > M}, |f(x)| ∂μ ≥ ε`. -/
private lemma exists_high_value_witness [IsFiniteMeasure μ] {F : Set (Lp ℝ 1 μ)}
    (hF : ¬ UnifIntegrable (fun f : F ↦ ⇑f.1) 1 μ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ threshold : ℝ≥0, ∃ f ∈ F,
      ε < ∫ a in {a | threshold ≤ ‖f a‖₊}, ‖f a‖ ∂μ := by
  have htail : ¬ ∀ ε : ℝ≥0∞, 0 < ε → ∃ threshold : ℝ≥0, ∀ f : F,
      eLpNorm ({a | threshold ≤ ‖f.1 a‖₊}.indicator (⇑f.1)) 1 μ ≤ ε := by
    intro h
    have hui : UniformIntegrable (fun f : F ↦ ⇑f.1) 1 μ :=
      (uniformIntegrable_iff (f := fun f : F ↦ ⇑f.1) (μ := μ)
        (p := 1) le_rfl (by norm_num)).mpr ⟨fun f ↦ Lp.aestronglyMeasurable f.1, h⟩
    exact hF hui.1
  push Not at htail
  obtain ⟨ε, hε, hwitness⟩ := htail
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  refine ⟨r, by exact_mod_cast hr, fun threshold ↦ ?_⟩
  obtain ⟨f, hf⟩ := hwitness threshold
  have hs : MeasurableSet {a | threshold ≤ ‖f.1 a‖₊} :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable f.1).measurable.nnnorm
  have hint := (memLp_one_iff_integrable.mp (Lp.memLp f.1)).indicator hs
  rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hint] at hf
  simp only [norm_indicator_eq_indicator_norm, integral_indicator hs] at hf
  refine ⟨f.1, f.2, ?_⟩
  by_contra hnot
  have hle := ENNReal.ofReal_le_ofReal (le_of_not_gt hnot)
  exact (not_lt_of_ge hle) (by simpa only [ENNReal.ofReal_coe_nnreal] using hrε.trans hf)

/-- Let `g` and `h` be lattice-disjoint elements of real `L¹(μ)`, and let
`M ≥ 0`. Then
`∫ x in {x | |g(x) + h(x)| > M}, |g(x) + h(x)| ∂μ ≤
  ‖g‖₁ + ∫ x in {x | |h(x)| > M}, |h(x)| ∂μ`. -/
private lemma high_value_integral_le_norm_add {g h : Lp ℝ 1 μ}
    (hdisj : IsVLDisjoint g h) (threshold : ℝ≥0) :
    (∫ a in {a | threshold ≤ ‖(g + h : Lp ℝ 1 μ) a‖₊},
      ‖(g + h : Lp ℝ 1 μ) a‖ ∂μ) ≤
      ‖g‖ + ∫ a in {a | threshold ≤ ‖h a‖₊}, ‖h a‖ ∂μ := by
  have hsumMeas : MeasurableSet {a | threshold ≤ ‖(g + h : Lp ℝ 1 μ) a‖₊} :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable (g + h)).measurable.nnnorm
  have hhMeas : MeasurableSet {a | threshold ≤ ‖h a‖₊} :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable h).measurable.nnnorm
  have hgInt := (memLp_one_iff_integrable.mp (Lp.memLp g)).norm
  have hhInt := (memLp_one_iff_integrable.mp (Lp.memLp h)).norm.indicator hhMeas
  rw [← integral_indicator hsumMeas, L1.norm_eq_integral_norm,
    ← integral_indicator hhMeas, ← integral_add hgInt hhInt]
  apply integral_mono_ae
    ((memLp_one_iff_integrable.mp (Lp.memLp (g + h))).norm.indicator hsumMeas)
    (hgInt.add hhInt)
  filter_upwards [coeFn_add g h, isVLDisjoint_iff_ae.mp hdisj] with a ha hzero
  change _ ≤ ‖g a‖ + {a | threshold ≤ ‖h a‖₊}.indicator (fun a ↦ ‖h a‖) a
  rcases hzero with hg | hh
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ha, Pi.add_apply, hg, zero_add,
      _root_.norm_zero]
    exact le_rfl
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ha, Pi.add_apply, hh, add_zero,
      _root_.norm_zero, ite_self]
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _

/-- Let `(fₙ)` be a norm-bounded sequence in real `L¹(μ)` and suppose that
`fₙ = gₙ + hₙ`, with `gₙ` and `hₙ` lattice disjoint for every `n`. If the
range of `(hₙ)` is almost order bounded, then the representatives of `(hₙ)`
are uniformly integrable and there is a constant `C ≥ 0` such that
`‖hₙ‖₁ ≤ C` for every `n`. -/
private lemma uniformIntegrable_remainder_of_splitting {f g h : ℕ → Lp ℝ 1 μ}
    (hbounded : Bornology.IsBounded (Set.range f))
    (hdecomp : ∀ n, f n = g n + h n) (hdisj : ∀ n, IsVLDisjoint (g n) (h n))
    (horder : AlmostOrderBounded (Set.range h)) :
    UniformIntegrable (fun n ↦ ⇑(h n)) 1 μ := by
  obtain ⟨C, hC, hbound⟩ := hbounded.exists_pos_norm_le
  have hui : UnifIntegrable (fun n ↦ ⇑(h n)) 1 μ :=
    (unifIntegrable_of_almostOrderBounded horder).comp
      (fun n : ℕ ↦ (⟨h n, Set.mem_range_self n⟩ : Set.range h))
  refine ⟨hui, ⟨C, hC.le⟩, fun n ↦ ?_⟩
  have hle : |h n| ≤ |f n| := by
    rw [hdecomp n, abs_add_of_isVLDisjoint (hdisj n)]
    exact le_add_of_nonneg_left (abs_nonneg (g n))
  have hnorm : ‖h n‖ ≤ C := (norm_le_norm_of_abs_le_abs hle).trans
    (hbound _ (Set.mem_range_self n))
  rw [← enorm_def, ← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hnorm).trans_eq (ENNReal.ofReal_eq_coe_nnreal _)

/-- Let `(fₙ)`, `(gₙ)`, and `(hₙ)` be sequences in real `L¹(μ)` such that
`fₙ = gₙ + hₙ` and `gₙ` and `hₙ` are lattice disjoint for every `n`.
Suppose that the representatives of `(hₙ)` are uniformly integrable and
that there are thresholds `Mₙ ≥ 0` with `Mₙ → ∞` and a constant `c > 0`
such that `∫ x in {x | |fₙ(x)| > Mₙ}, |fₙ(x)| ∂μ ≥ c` for every `n`.
Then `‖gₙ‖₁ > c / 2` for all sufficiently large `n`. -/
private lemma eventually_norm_fragment_gt {f g h : ℕ → Lp ℝ 1 μ}
    {index : ℕ → ℕ} (hindex : Tendsto index atTop atTop)
    (hdecomp : ∀ n, f n = g n + h n) (hdisj : ∀ n, IsVLDisjoint (g n) (h n))
    (hui : UniformIntegrable (fun n ↦ ⇑(h n)) 1 μ) {ε : ℝ} (hε : 0 < ε)
    (hwitness : ∀ n : ℕ,
      ε < ∫ a in {a | (index n : ℝ≥0) ≤ ‖f n a‖₊}, ‖f n a‖ ∂μ) :
    ∀ᶠ n in atTop, ε / 2 < ‖g n‖ := by
  obtain ⟨threshold, htail⟩ := hui.spec (by norm_num) (by norm_num)
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨start, hstart⟩ := exists_nat_gt (threshold : ℝ)
  filter_upwards [hindex.eventually (eventually_ge_atTop start)] with n hn
  have hhsmall : (∫ a in {a | threshold ≤ ‖h n a‖₊}, ‖h n a‖ ∂μ) ≤ ε / 2 := by
    have ht := htail n
    have hmeas : MeasurableSet {a | threshold ≤ ‖h n a‖₊} :=
      measurableSet_le measurable_const (Lp.stronglyMeasurable (h n)).measurable.nnnorm
    have hint := (memLp_one_iff_integrable.mp (Lp.memLp (h n))).indicator hmeas
    rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hint] at ht
    simp only [norm_indicator_eq_indicator_norm, integral_indicator hmeas] at ht
    exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp ht
  have hthreshold : threshold ≤ (index n : ℝ≥0) := by
    exact_mod_cast hstart.le.trans (Nat.cast_le.mpr hn : (start : ℝ) ≤ (index n : ℝ))
  have htailSmall : (∫ a in {a | (index n : ℝ≥0) ≤ ‖h n a‖₊}, ‖h n a‖ ∂μ) ≤ ε / 2 :=
    (setIntegral_mono_set
      (memLp_one_iff_integrable.mp (Lp.memLp (h n))).norm.integrableOn
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ ha ↦ hthreshold.trans ha)).trans hhsmall
  have hbound := high_value_integral_le_norm_add (hdisj n) (index n)
  rw [← hdecomp n] at hbound
  have hw := hwitness n
  linarith

/-- Let `μ` be a finite measure, let `F ⊆ L¹(μ)` be a family of real-valued
functions, and let `(fₙ)` be a norm-bounded sequence in `F`. Suppose that for
some `c > 0` and every `n`,
`∫ x in {x | |fₙ(x)| > n}, |fₙ(x)| ∂μ ≥ c`.
Then there is a pairwise disjoint sequence `(Aₙ)` of measurable sets for
which `∫ x in Aₙ, |f(x)| ∂μ` fails to converge to zero uniformly for `f ∈ F`. -/
private lemma not_disjoint_set_test_of_high_value_witnesses [IsFiniteMeasure μ]
    {F : Set (Lp ℝ 1 μ)} {f : ℕ → Lp ℝ 1 μ} (hmem : ∀ n, f n ∈ F)
    (hbounded : Bornology.IsBounded (Set.range f)) {ε : ℝ} (hε : 0 < ε)
    (hwitness : ∀ n : ℕ, ε < ∫ a in {a | (n : ℝ≥0) ≤ ‖f n a‖₊}, ‖f n a‖ ∂μ)
    (htest : ∀ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) →
      Pairwise (fun i j ↦ Disjoint (s i) (s j)) →
      TendstoUniformly (fun n (f : F) ↦ ∫ a in s n, ‖f.1 a‖ ∂μ) (fun _ ↦ 0) atTop) :
    False := by
  obtain ⟨subseq, hsubseq, g, h, hdecomp, hdisj, horder, hgh⟩ :=
    exists_subsequence_splitting hbounded
  have hui := uniformIntegrable_remainder_of_splitting
    (hbounded.subset (Set.range_comp_subset_range subseq f)) hdecomp hgh horder
  have hlarge := eventually_norm_fragment_gt hsubseq.tendsto_atTop hdecomp hgh hui hε
    (fun n ↦ hwitness (subseq n))
  obtain ⟨s, hs, hd, hsupport⟩ := exists_pairwise_disjoint_supports hdisj
  have hsmall := Metric.tendstoUniformly_iff.mp (htest s hs hd) (ε / 2) (half_pos hε)
  obtain ⟨n, hn, hnorm⟩ := (hsmall.and hlarge).exists
  have hnear := hn ⟨f (subseq n), hmem (subseq n)⟩
  have hnonneg : 0 ≤ ∫ a in s n, ‖f (subseq n) a‖ ∂μ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hnear
  exact (not_lt_of_ge hnorm.le) ((norm_fragment_le_setIntegral
    (hdecomp n) (hgh n) (hs n) (hsupport n)).trans_lt hnear)

/-- Let `μ` be a finite measure and let `F` be a norm-bounded subset of real
`L¹(μ)`. Suppose that for every pairwise disjoint sequence `(Aₙ)` of
measurable sets, `∫ x in Aₙ, |f(x)| ∂μ` tends to zero as `n → ∞`, uniformly
for `f ∈ F`. Then `F` is equi-integrable. -/
theorem unifIntegrable_of_disjoint_set_test [IsFiniteMeasure μ]
    {F : Set (Lp ℝ 1 μ)} (hbounded : Bornology.IsBounded F)
    (htest : ∀ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) →
      Pairwise (fun i j ↦ Disjoint (s i) (s j)) →
      TendstoUniformly (fun n (f : F) ↦ ∫ a in s n, ‖f.1 a‖ ∂μ) (fun _ ↦ 0) atTop) :
    UnifIntegrable (fun f : F ↦ ⇑f.1) 1 μ := by
  by_contra hF
  obtain ⟨ε, hε, hwitness⟩ := exists_high_value_witness hF
  choose f hf htail using fun n : ℕ ↦ hwitness (n : ℝ≥0)
  have hfbounded : Bornology.IsBounded (Set.range f) := hbounded.subset (by
    rintro _ ⟨n, rfl⟩
    exact hf n)
  exact not_disjoint_set_test_of_high_value_witnesses hf hfbounded hε htail htest

/-- Let `μ` be a finite measure and let `F` be a norm-bounded subset of real
`L¹(μ)` that is not equi-integrable. Then there exist a sequence `(fₙ)` in `F`,
sequences `(gₙ)` and `(hₙ)` in `L¹(μ)`, and a constant `c > 0` such that
`fₙ = gₙ + hₙ`, `‖gₙ‖₁ ≥ c`, and `gₙ` and `hₙ` are lattice disjoint for
every `n`. Moreover, `(gₙ)` is pairwise lattice disjoint and the range of
`(hₙ)` is almost order bounded. -/
theorem exists_splitting_of_not_unifIntegrable [IsFiniteMeasure μ]
    {F : Set (Lp ℝ 1 μ)} (hbounded : Bornology.IsBounded F)
    (hF : ¬ UnifIntegrable (fun f : F ↦ ⇑f.1) 1 μ) :
    ∃ c : ℝ, 0 < c ∧ ∃ f g h : ℕ → Lp ℝ 1 μ,
      (∀ n, f n ∈ F) ∧ (∀ n, f n = g n + h n) ∧
      Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) ∧
      AlmostOrderBounded (Set.range h) ∧ (∀ n, IsVLDisjoint (g n) (h n)) ∧
      ∀ n, c ≤ ‖g n‖ := by
  obtain ⟨ε, hε, hwitness⟩ := exists_high_value_witness hF
  choose f hf htail using fun n : ℕ ↦ hwitness (n : ℝ≥0)
  have hfbounded : Bornology.IsBounded (Set.range f) := hbounded.subset (by
    rintro _ ⟨n, rfl⟩
    exact hf n)
  obtain ⟨subseq, hsubseq, g, h, hdecomp, hdisj, horder, hgh⟩ :=
    exists_subsequence_splitting hfbounded
  have hui := uniformIntegrable_remainder_of_splitting
    (hfbounded.subset (Set.range_comp_subset_range subseq f)) hdecomp hgh horder
  obtain ⟨start, hstart⟩ := eventually_atTop.mp
    (eventually_norm_fragment_gt hsubseq.tendsto_atTop hdecomp hgh hui hε
      (fun n ↦ htail (subseq n)))
  refine ⟨ε / 2, half_pos hε, fun n ↦ f (subseq (n + start)),
    fun n ↦ g (n + start), fun n ↦ h (n + start), fun n ↦ hf _,
    fun n ↦ hdecomp _, ?_, ?_, fun n ↦ hgh _,
    fun n ↦ (hstart (n + start) (Nat.le_add_left start n)).le⟩
  · intro i j hij
    exact hdisj (fun heq ↦ hij (Nat.add_right_cancel heq))
  · intro δ hδ
    obtain ⟨u, hu, hsmall⟩ := horder δ hδ
    refine ⟨u, hu, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hsmall _ (Set.mem_range_self (n + start))

/-- Let `f`, `g`, and `h` belong to real `L¹(μ)` and suppose that `f = g + h`.
If `g` vanishes `μ`-almost everywhere outside `s` and `t` is a measurable
set disjoint from `s`, then `∫ x in t, |f(x)| ∂μ = ∫ x in t, |h(x)| ∂μ`. -/
private lemma setIntegral_norm_eq_remainder {f g h : Lp ℝ 1 μ}
    (hdecomp : f = g + h) {s t : Set α} (ht : MeasurableSet t)
    (hd : Disjoint s t) (hsupport : ⇑g =ᵐ[μ] s.indicator (⇑g)) :
    (∫ a in t, ‖f a‖ ∂μ) = ∫ a in t, ‖h a‖ ∂μ := by
  rw [hdecomp]
  apply integral_congr_ae
  filter_upwards [(coeFn_add g h).filter_mono ae_restrict_le,
    hsupport.filter_mono ae_restrict_le, ae_restrict_mem ht] with a ha hg hat
  have hnot : a ∉ s := fun has ↦ Set.disjoint_left.mp hd has hat
  rw [Set.indicator_of_notMem hnot] at hg
  rw [ha, Pi.add_apply, hg, zero_add]

/-- Let `μ` be a finite measure, let `F` be an equi-integrable subset of real
`L¹(μ)`, and let `(Aₙ)` be a pairwise disjoint sequence of measurable sets.
Given any sequence `(εₙ)` of positive real numbers, there is a subsequence
`(A_{kₙ})` such that `∫ x in A_{kₙ}, |f(x)| ∂μ < εₙ` for every `n` and
every `f ∈ F`. -/
private lemma exists_subseq_setIntegral_norm_lt [IsFiniteMeasure μ]
    {F : Set (Lp ℝ 1 μ)} (hF : UnifIntegrable (fun f : F ↦ ⇑f.1) 1 μ)
    {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    {bound : ℕ → ℝ} (hbound : ∀ n, 0 < bound n) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧
      ∀ n (f : F), (∫ a in s (subseq n), ‖f.1 a‖ ∂μ) < bound n := by
  have hlim := tendstoUniformly_setIntegral_norm_of_disjoint hF hs hd
  refine extraction_forall_of_eventually
    (P := fun n k ↦ ∀ f : F, (∫ a in s k, ‖f.1 a‖ ∂μ) < bound n) ?_
  intro n
  filter_upwards [Metric.tendstoUniformly_iff.mp hlim (bound n) (hbound n)] with k hk
  intro f
  have hnonneg : 0 ≤ ∫ a in s k, ‖f.1 a‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hsmall := hk f
  rwa [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hsmall

/-- Let `μ` be a finite measure and let `F` be a norm-bounded subset of real
`L¹(μ)` that is not equi-integrable. Then there exist a sequence `(fₙ)` in `F`,
a pairwise disjoint sequence `(Aₙ)` of measurable sets, and a constant `c > 0`
such that `∫ x in Aₙ, |fₙ(x)| ∂μ ≥ c` for every `n`, and
`∫ x in Aₙ, |fₘ(x)| ∂μ ≤ c * (1 / 2) ^ (n + 2)` whenever `m ≠ n`. -/
theorem exists_disjoint_integral_bounds_of_not_unifIntegrable [IsFiniteMeasure μ]
    {F : Set (Lp ℝ 1 μ)} (hbounded : Bornology.IsBounded F)
    (hF : ¬ UnifIntegrable (fun f : F ↦ ⇑f.1) 1 μ) :
    ∃ c : ℝ, 0 < c ∧ ∃ f : ℕ → Lp ℝ 1 μ, ∃ s : ℕ → Set α,
      (∀ n, f n ∈ F) ∧ (∀ n, MeasurableSet (s n)) ∧
      Pairwise (fun i j ↦ Disjoint (s i) (s j)) ∧
      (∀ n, c ≤ ∫ a in s n, ‖f n a‖ ∂μ) ∧
      ∀ i j : ℕ, i ≠ j → (∫ a in s j, ‖f i a‖ ∂μ) ≤ c * (1 / 2 : ℝ) ^ (j + 2) := by
  obtain ⟨c, hc, f, g, h, hmem, hdecomp, hdisj, horder, hgh, hnorm⟩ :=
    exists_splitting_of_not_unifIntegrable hbounded hF
  obtain ⟨s, hs, hd, hsupport⟩ := exists_pairwise_disjoint_supports hdisj
  obtain ⟨subseq, hsubseq, hsmall⟩ := exists_subseq_setIntegral_norm_lt
    (unifIntegrable_of_almostOrderBounded horder) hs hd
    (bound := fun n ↦ c * (1 / 2 : ℝ) ^ (n + 2))
    (fun _ ↦ mul_pos hc (pow_pos (by norm_num) _))
  refine ⟨c, hc, fun n ↦ f (subseq n), fun n ↦ s (subseq n),
    fun n ↦ hmem _, fun n ↦ hs _, fun i j hij ↦ hd (hsubseq.injective.ne hij), ?_, ?_⟩
  · intro n
    exact (hnorm _).trans (norm_fragment_le_setIntegral (hdecomp (subseq n))
      (hgh (subseq n)) (hs (subseq n)) (hsupport (subseq n)))
  · intro i j hij
    rw [setIntegral_norm_eq_remainder (hdecomp (subseq i)) (hs (subseq j))
      (hd (hsubseq.injective.ne hij)) (hsupport (subseq i))]
    exact (hsmall j ⟨h (subseq i), Set.mem_range_self (subseq i)⟩).le

end MeasureTheory.Lp
