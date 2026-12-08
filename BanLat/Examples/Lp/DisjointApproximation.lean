/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.Disjointification
import BanLat.Examples.Lp.ConvergenceInMeasure
import BanLat.Examples.Lp.Disjoint
import BanLat.RieszDec
import BanLat.Tactic.LLexpr
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Disjoint approximations in real `L¹`

Let `μ` be a finite measure and let `(fₙ)` be a norm-bounded sequence in real
`L¹(μ)` that converges to zero in measure. The theorem
`MeasureTheory.Lp.exists_disjoint_subseq_of_tendstoInMeasure` gives a
subsequence `(f_{nₖ})` and sequences `(gₖ)` and `(rₖ)` in `L¹(μ)` such that
`f_{nₖ} = gₖ + rₖ` for every `k`. The sequence `(gₖ)` is pairwise disjoint,
`‖rₖ‖₁ → 0`, and `gₖ` and `rₖ` are disjoint for every `k`.
-/

open MeasureTheory Filter Finset
open scoped Topology

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- For a positive sequence `f` in real `L¹(μ)` converging to zero in measure,
where `μ` is finite, every positive `v ∈ L¹(μ)` and natural numbers `n, start`
admit an index after `start` whose overlap with `4^n • v` has norm below `2⁻ⁿ`. -/
private lemma exists_next_small_overlap [IsFiniteMeasure μ] {f : ℕ → Lp ℝ 1 μ}
    (hpos : ∀ n, 0 ≤ f n) (hlim : TendstoInMeasure μ (fun n ↦ ⇑(f n)) atTop 0)
    (n start : ℕ) {v : Lp ℝ 1 μ} (hv : 0 ≤ v) :
    ∃ index > start, ‖f index ⊓ ((4 : ℝ) ^ n • v)‖ < ((2 : ℝ) ^ n)⁻¹ := by
  have hnorm : Tendsto (fun index ↦ ‖|f index| ⊓ ((4 : ℝ) ^ n • v)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using
      (tendsto_abs_inf_of_tendstoInMeasure hlim (smul_nonneg (by positivity) hv)).norm
  have hsmall := (tendsto_order.mp hnorm).2 _ (by positivity : 0 < ((2 : ℝ) ^ n)⁻¹)
  obtain ⟨index, hindex, hsmall⟩ := ((eventually_gt_atTop start).and hsmall).exists
  exact ⟨index, hindex, by simpa only [abs_of_nonneg (hpos index)] using hsmall⟩

/-- A positive sequence in real `L¹(μ)` converging to zero in measure, with `μ`
finite, has a strictly increasing subsequence whose `n`-th term has overlap of
norm below `2⁻ⁿ` with `4^n` times the sum of its preceding terms. -/
private lemma exists_subseq_small_overlap [IsFiniteMeasure μ] {f : ℕ → Lp ℝ 1 μ}
    (hpos : ∀ n, 0 ≤ f n) (hlim : TendstoInMeasure μ (fun n ↦ ⇑(f n)) atTop 0) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∀ n,
      ‖f (subseq n) ⊓ ((4 : ℝ) ^ n • ∑ i ∈ range n, f (subseq i))‖ <
        ((2 : ℝ) ^ n)⁻¹ := by
  choose next hnext hsmall using fun n start (v : {v : Lp ℝ 1 μ // 0 ≤ v}) ↦
    exists_next_small_overlap hpos hlim n start v.2
  let State := ℕ × {v : Lp ℝ 1 μ // 0 ≤ v}
  let step (n : ℕ) (s : State) : State :=
    (next n s.1 s.2, ⟨s.2.1 + f (next n s.1 s.2), add_nonneg s.2.2 (hpos _)⟩)
  let state : ℕ → State := Nat.rec (0, ⟨0, le_rfl⟩) step
  let subseq : ℕ → ℕ := fun n ↦ (state (n + 1)).1
  have hsum (n : ℕ) : (state n).2.1 = ∑ i ∈ range n, f (subseq i) := by
    induction n with
    | zero => simp [state]
    | succ n ih =>
      change (state n).2.1 + f (subseq n) = _
      rw [sum_range_succ, ih]
  refine ⟨subseq, strictMono_nat_of_lt_succ (fun n ↦ ?_), fun n ↦ ?_⟩
  · exact hnext (n + 1) (state (n + 1)).1 (state (n + 1)).2
  · rw [← hsum n]
    exact hsmall n (state n).1 (state n).2

/-- A norm-bounded positive sequence `f` in real `L¹(μ)` admits a positive
element `e ∈ L¹(μ)` such that `f n ≤ 2^n • e` for every natural number `n`. -/
private lemma exists_dyadic_order_bound {f : ℕ → Lp ℝ 1 μ}
    (hpos : ∀ n, 0 ≤ f n) (hbounded : Bornology.IsBounded (Set.range f)) :
    ∃ e : Lp ℝ 1 μ, 0 ≤ e ∧ ∀ n, f n ≤ (2 : ℝ) ^ n • e := by
  obtain ⟨C, _, hbound⟩ := hbounded.exists_pos_norm_le
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * C) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right C
  have hsum : Summable (fun n ↦ ((2 : ℝ) ^ n)⁻¹ • f n) := by
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rw [norm_smul, abs_of_nonneg (by positivity)]
    simpa only [one_div, inv_pow] using mul_le_mul_of_nonneg_left
      (hbound (f n) (Set.mem_range_self n)) (by positivity : 0 ≤ ((2 : ℝ) ^ n)⁻¹)
  have hnonneg (n) : 0 ≤ ((2 : ℝ) ^ n)⁻¹ • f n := smul_nonneg (by positivity) (hpos n)
  refine ⟨∑' n, ((2 : ℝ) ^ n)⁻¹ • f n, tsum_nonneg hnonneg, fun n ↦ ?_⟩
  calc
    f n = (2 : ℝ) ^ n • (((2 : ℝ) ^ n)⁻¹ • f n) := by
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    _ ≤ (2 : ℝ) ^ n • ∑' i, ((2 : ℝ) ^ i)⁻¹ • f i :=
      smul_le_smul_of_nonneg_left (hsum.le_tsum n (fun i _ ↦ hnonneg i)) (by positivity)

/-- For nonnegative `x, a, b ∈ L¹(μ)`, the norm of the difference between `x`
and `(x - a - b)⁺` is at most `‖b‖ + ‖x ⊓ a‖`. -/
private lemma norm_sub_posPart_sub_le {x a b : Lp ℝ 1 μ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖x - (x - a - b)⁺‖ ≤ ‖b‖ + ‖x ⊓ a‖ := by
  have hnonneg : 0 ≤ x - (x - a - b)⁺ := by llarith
  have hle : x - (x - a - b)⁺ ≤ b + x ⊓ a := by llarith
  calc
    _ ≤ ‖b + x ⊓ a‖ := norm_le_norm_of_abs_le_abs (by
      rw [abs_of_nonneg hnonneg, abs_of_nonneg (add_nonneg hb (le_inf hx ha))]
      exact hle)
    _ ≤ ‖b‖ + ‖x ⊓ a‖ := norm_add_le _ _

/-- Suppose a positive sequence `f` in real `L¹(μ)` satisfies `f n ≤ 2^n • e`
for `e ≥ 0`, and its overlap with `4^n` times the preceding sum has norm below
`2⁻ⁿ`. It admits disjoint positive approximants below `f n`, with errors bounded
by `2⁻ⁿ * (‖e‖ + 1)`. -/
private lemma exists_disjoint_dyadic_approximation {f : ℕ → Lp ℝ 1 μ} {e : Lp ℝ 1 μ}
    (hpos : ∀ n, 0 ≤ f n) (he : 0 ≤ e) (hbound : ∀ n, f n ≤ (2 : ℝ) ^ n • e)
    (hoverlap : ∀ n, ‖f n ⊓ ((4 : ℝ) ^ n • ∑ i ∈ range n, f i)‖ < ((2 : ℝ) ^ n)⁻¹) :
    ∃ g : ℕ → Lp ℝ 1 μ, (∀ n, 0 ≤ g n ∧ g n ≤ f n) ∧
      Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) ∧
      ∀ n, ‖f n - g n‖ ≤ ((2 : ℝ) ^ n)⁻¹ * (‖e‖ + 1) := by
  let g := fun n ↦ (f n - (4 : ℝ) ^ n • ∑ i ∈ range n, f i - ((2 : ℝ) ^ n)⁻¹ • e)⁺
  have ha (n) : 0 ≤ (4 : ℝ) ^ n • ∑ i ∈ range n, f i :=
    smul_nonneg (by positivity) (sum_nonneg fun i _ ↦ hpos i)
  have hb (n) : 0 ≤ ((2 : ℝ) ^ n)⁻¹ • e := smul_nonneg (by positivity) he
  refine ⟨g, fun n ↦ ⟨posPart_nonneg _, ?_⟩,
    pairwise_isVLDisjoint_dyadic_posPart hpos he hbound, fun n ↦ ?_⟩
  · change (f n - (4 : ℝ) ^ n • ∑ i ∈ range n, f i - ((2 : ℝ) ^ n)⁻¹ • e)⁺ ≤ f n
    rw [posPart_def]
    exact sup_le ((sub_le_self _ (hb n)).trans (sub_le_self _ (ha n))) (hpos n)
  · calc
      ‖f n - g n‖ ≤ ‖((2 : ℝ) ^ n)⁻¹ • e‖ +
          ‖f n ⊓ ((4 : ℝ) ^ n • ∑ i ∈ range n, f i)‖ :=
        norm_sub_posPart_sub_le (hpos n) (ha n) (hb n)
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ‖e‖ + ((2 : ℝ) ^ n)⁻¹ := by
        rw [norm_smul, abs_of_nonneg (by positivity)]
        exact add_le_add le_rfl (hoverlap n).le
      _ = ((2 : ℝ) ^ n)⁻¹ * (‖e‖ + 1) := by ring

/-- A norm-bounded positive sequence in real `L¹(μ)` converging to zero in
measure, with `μ` finite, has a subsequence admitting pairwise disjoint positive
approximants below its terms, with differences converging to zero in norm. -/
private lemma exists_positive_disjoint_approximation [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} (hpos : ∀ n, 0 ≤ f n)
    (hbounded : Bornology.IsBounded (Set.range f))
    (hlim : TendstoInMeasure μ (fun n ↦ ⇑(f n)) atTop 0) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∃ g : ℕ → Lp ℝ 1 μ,
      (∀ n, 0 ≤ g n ∧ g n ≤ f (subseq n)) ∧
      Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) ∧
      Tendsto (fun n ↦ f (subseq n) - g n) atTop (𝓝 0) := by
  obtain ⟨subseq, hsubseq, hoverlap⟩ := exists_subseq_small_overlap hpos hlim
  obtain ⟨e, he, hbound⟩ := exists_dyadic_order_bound (fun n ↦ hpos (subseq n))
    (hbounded.subset (Set.range_comp_subset_range subseq f))
  obtain ⟨g, hg, hdisj, herror⟩ :=
    exists_disjoint_dyadic_approximation (fun n ↦ hpos (subseq n)) he hbound hoverlap
  refine ⟨subseq, hsubseq, g, hg, hdisj, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun n ↦ norm_nonneg _) herror
  simpa only [one_div, inv_pow, zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (‖e‖ + 1)

/-- If `0 ≤ u ≤ f` in real `L¹(μ)` and `d` is the restriction of `f` to the
support of `u`, then `u ≤ d ≤ f` and `d` is disjoint from `f - d`. -/
private lemma support_restriction_properties {f u d : Lp ℝ 1 μ}
    (hu : 0 ≤ u) (huf : u ≤ f)
    (hd : ⇑d =ᵐ[μ] {a | u a ≠ 0}.indicator (f : α → ℝ)) :
    u ≤ d ∧ d ≤ f ∧ IsVLDisjoint d (f - d) := by
  classical
  refine ⟨(coeFn_le u d).mp ?_, (coeFn_le d f).mp ?_, isVLDisjoint_iff_ae.mpr ?_⟩
  · filter_upwards [hd, (coeFn_le u f).mpr huf] with a hda hufa
    rw [hda]
    by_cases ha : u a = 0 <;> simp [Set.indicator, ha, hufa]
  · filter_upwards [hd, (coeFn_nonneg f).mpr (hu.trans huf)] with a hda hfa
    rw [hda]
    change (0 : ℝ) ≤ f a at hfa
    by_cases ha : u a = 0
    · simpa [Set.indicator, ha] using hfa
    · simp [Set.indicator, ha]
  · filter_upwards [hd, coeFn_sub f d] with a hda hsub
    rw [hsub, Pi.sub_apply, hda]
    by_cases ha : u a = 0 <;> simp [Set.indicator, ha]

/-- If positive, pairwise disjoint `u n ∈ L¹(μ)` satisfy `u n ≤ f n`, then
there are pairwise disjoint `d n` with `u n ≤ d n ≤ f n`, each disjoint from
its remainder `f n - d n`. -/
private lemma exists_disjoint_fragments {f u : ℕ → Lp ℝ 1 μ}
    (hpos : ∀ n, 0 ≤ u n) (huf : ∀ n, u n ≤ f n)
    (hdisj : Pairwise fun i j ↦ IsVLDisjoint (u i) (u j)) :
    ∃ d : ℕ → Lp ℝ 1 μ,
      (∀ n, u n ≤ d n ∧ d n ≤ f n ∧ IsVLDisjoint (d n) (f n - d n)) ∧
      Pairwise (fun i j ↦ IsVLDisjoint (d i) (d j)) := by
  classical
  have hs (n) : MeasurableSet {a | u n a ≠ 0} :=
    measurableSet_support (Lp.stronglyMeasurable (u n)).measurable
  let d (n) := (MemLp.indicator (hs n).nullMeasurableSet (Lp.memLp (f n))).toLp
    ({a | u n a ≠ 0}.indicator (f n : α → ℝ))
  have hd (n) : ⇑(d n) =ᵐ[μ] {a | u n a ≠ 0}.indicator (f n : α → ℝ) :=
    MemLp.coeFn_toLp _
  refine ⟨d, fun n ↦ support_restriction_properties (hpos n) (huf n) (hd n), ?_⟩
  intro i j hij
  apply isVLDisjoint_iff_ae.mpr
  filter_upwards [hd i, hd j, isVLDisjoint_iff_ae.mp (hdisj hij)] with a hi hj ha
  rw [hi, hj]
  rcases ha with ha | ha
  · left; simp [Set.indicator, ha]
  · right; simp [Set.indicator, ha]

/-- A norm-bounded positive sequence in real `L¹(μ)` converging to zero in
measure, with `μ` finite, has a subsequence with pairwise disjoint positive
fragments below its terms. The remainders are disjoint from their fragments
and converge to zero in norm. -/
private lemma exists_positive_disjoint_fragments [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} (hpos : ∀ n, 0 ≤ f n)
    (hbounded : Bornology.IsBounded (Set.range f))
    (hlim : TendstoInMeasure μ (fun n ↦ ⇑(f n)) atTop 0) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∃ g : ℕ → Lp ℝ 1 μ,
      (∀ n, 0 ≤ g n ∧ g n ≤ f (subseq n) ∧
        IsVLDisjoint (g n) (f (subseq n) - g n)) ∧
      Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) ∧
      Tendsto (fun n ↦ f (subseq n) - g n) atTop (𝓝 0) := by
  obtain ⟨subseq, hsubseq, u, hu, hdisj, hconv⟩ :=
    exists_positive_disjoint_approximation hpos hbounded hlim
  obtain ⟨g, hg, hgdisj⟩ :=
    exists_disjoint_fragments (fun n ↦ (hu n).1) (fun n ↦ (hu n).2) hdisj
  refine ⟨subseq, hsubseq, g, fun n ↦ ⟨(hu n).1.trans (hg n).1, (hg n).2⟩,
    hgdisj, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hnorm : Tendsto (fun n ↦ ‖f (subseq n) - u n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hconv.norm
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hnorm
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (sub_nonneg.mpr (hg n).2.1),
    abs_of_nonneg (sub_nonneg.mpr (hu n).2)]
  exact sub_le_sub_left (hg n).1 _

/-- Suppose positive disjoint `u n ≤ |f n|` in real `L¹(μ)` are disjoint from
their remainders, and those remainders converge to zero in norm. Then `f n`
decomposes into a disjoint sequence and a norm-null sequence, with the two
parts disjoint at each index. -/
private lemma exists_signed_disjoint_decomposition {f u : ℕ → Lp ℝ 1 μ}
    (hpos : ∀ n, 0 ≤ u n) (huf : ∀ n, u n ≤ |f n|)
    (hdisj : Pairwise fun i j ↦ IsVLDisjoint (u i) (u j))
    (hrem : ∀ n, IsVLDisjoint (u n) (|f n| - u n))
    (hconv : Tendsto (fun n ↦ |f n| - u n) atTop (𝓝 0)) :
    ∃ g h : ℕ → Lp ℝ 1 μ, (∀ n, f n = g n + h n) ∧
      Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) ∧
      Tendsto h atTop (𝓝 0) ∧ ∀ n, IsVLDisjoint (g n) (h n) := by
  choose g h hsum hg hh using fun n ↦ exists_abs_decomposition (hpos n)
    (sub_nonneg.mpr (huf n)) (by abel : |f n| = u n + (|f n| - u n))
  refine ⟨g, h, hsum, ?_, tendsto_zero_iff_norm_tendsto_zero.mpr ?_, ?_⟩
  · intro i j hij
    change |g i| ⊓ |g j| = 0
    rw [hg i, hg j]
    exact inf_eq_zero_of_isVLDisjoint (hpos i) (hpos j) (hdisj hij)
  · have hnorm (n) : ‖h n‖ = ‖|f n| - u n‖ := by
      rw [← norm_abs_eq_norm (h n), hh n]
    simpa only [hnorm, norm_zero] using hconv.norm
  · intro n
    change |g n| ⊓ |h n| = 0
    rw [hg n, hh n]
    exact inf_eq_zero_of_isVLDisjoint (hpos n) (sub_nonneg.mpr (huf n)) (hrem n)

/-- **Kadec–Pełczyński theorem for real `L¹`.**
Let `μ` be a finite measure and let `(fₙ)` be a norm-bounded sequence in real
`L¹(μ)` that converges to zero in measure. Then there exist a subsequence
`(f_{nₖ})` and sequences `(gₖ)` and `(hₖ)` in `L¹(μ)` such that
`f_{nₖ} = gₖ + hₖ` for every `k`. The sequence `(gₖ)` is pairwise disjoint,
`‖hₖ‖₁ → 0`, and `gₖ` and `hₖ` are disjoint for every `k`. -/
theorem exists_disjoint_subseq_of_tendstoInMeasure [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} (hbounded : Bornology.IsBounded (Set.range f))
    (hlim : TendstoInMeasure μ (fun n ↦ ⇑(f n)) atTop 0) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∃ g h : ℕ → Lp ℝ 1 μ,
      (∀ n, f (subseq n) = g n + h n) ∧
      Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) ∧
      Tendsto h atTop (𝓝 0) ∧ ∀ n, IsVLDisjoint (g n) (h n) := by
  have habsbounded : Bornology.IsBounded (Set.range fun n ↦ |f n|) := by
    obtain ⟨C, hC⟩ := hbounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [norm_abs_eq_norm] using hC (f n) (Set.mem_range_self n)
  have habslim : TendstoInMeasure μ (fun n ↦ ⇑(|f n|)) atTop 0 :=
    tendstoInMeasure_zero_of_abs_le hlim (fun n ↦ by simp only [abs_abs, le_refl])
  obtain ⟨subseq, hsubseq, u, hu, hdisj, hconv⟩ :=
    exists_positive_disjoint_fragments (fun n ↦ abs_nonneg (f n)) habsbounded habslim
  obtain ⟨g, h, hsum, hg, hh, hgh⟩ :=
    exists_signed_disjoint_decomposition (f := fun n ↦ f (subseq n))
      (fun n ↦ (hu n).1) (fun n ↦ (hu n).2.1) hdisj (fun n ↦ (hu n).2.2) hconv
  exact ⟨subseq, hsubseq, g, h, hsum, hg, hh, hgh⟩

end MeasureTheory.Lp
