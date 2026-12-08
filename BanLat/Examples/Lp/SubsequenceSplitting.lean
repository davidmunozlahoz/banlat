/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.Examples.Lp.AlmostOrderBounded
import BanLat.Examples.Lp.DisjointApproximation
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Sequences

/-!
# Subsequence splitting in real `L¹`

Let `μ` be a finite measure and let `(fₙ)` be a norm-bounded sequence in real
`L¹(μ)`. The Subsequence Splitting Lemma
(`MeasureTheory.Lp.exists_subsequence_splitting`) gives a subsequence
`(f_{nₖ})` and sequences `(gₖ)` and `(hₖ)` in `L¹(μ)` such that
`f_{nₖ} = gₖ + hₖ` for every `k`. The sequence `(gₖ)` is pairwise disjoint,
the range of `(hₖ)` is almost order bounded, and `gₖ` and `hₖ` are disjoint
for every `k`.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Let `μ` be a finite measure and let `(fₙ)` be a sequence in real `L¹(μ)`.
There exist a subsequence `(f_{nⱼ})` and a sequence of real numbers `limit`
such that, for every `k : ℕ`, the measures of the sets
`{a | |f_{nⱼ}(a)| > k}` converge to `limit k` as `j → ∞`. -/
private lemma exists_subseq_distribution_limit [IsFiniteMeasure μ]
    (f : ℕ → Lp ℝ 1 μ) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∃ distributionLimit : ℕ → ℝ,
      (∀ k, 0 ≤ distributionLimit k ∧ distributionLimit k ≤ μ.real Set.univ) ∧
      ∀ k : ℕ, Tendsto (fun n ↦ μ.real {a | (k : ℝ) < ‖f (subseq n) a‖})
        atTop (𝓝 (distributionLimit k)) := by
  let distributions : ℕ → ℕ → Set.Icc (0 : ℝ) (μ.real Set.univ) :=
    fun n k ↦ ⟨μ.real {a | (k : ℝ) < ‖f n a‖},
      measureReal_nonneg, measureReal_mono (Set.subset_univ _)⟩
  obtain ⟨limit, subseq, hsubseq, hlim⟩ := CompactSpace.tendsto_subseq distributions
  refine ⟨subseq, hsubseq, fun k ↦ (limit k).val, fun k ↦ (limit k).property, ?_⟩
  intro k
  exact continuous_subtype_val.tendsto (limit k) |>.comp (hlim.apply_nhds k)

/-- Let `value` be a nonnegative real number. Count the integers from `1` to
`count` that are strictly less than `value`. This count is at most `value`. -/
private lemma sum_threshold_indicators_le {value : ℝ} (hvalue : 0 ≤ value)
    (count : ℕ) :
    ∑ k ∈ Finset.range count, (if (k + 1 : ℝ) < value then 1 else 0) ≤ value := by
  induction count with
  | zero => simpa using hvalue
  | succ count ih =>
    rw [Finset.sum_range_succ]
    by_cases hlt : (count + 1 : ℝ) < value
    · rw [ite_eq_left hlt]
      have hcount :
          ∑ k ∈ Finset.range count, (if (k + 1 : ℝ) < value then 1 else 0) ≤
            (count : ℝ) := by
        calc
          _ ≤ ∑ _k ∈ Finset.range count, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = count := by simp
      linarith
    · simpa only [ite_eq_right hlt, add_zero] using ih

/-- Let `μ` be a finite measure and let `f ∈ L¹(μ)`. For each integer `k`
from `1` to `count`, take the measure of the set `{a | |f(a)| > k}`.
The sum of these measures is at most the `L¹` norm of `f`. -/
private lemma sum_distribution_le_norm [IsFiniteMeasure μ] (f : Lp ℝ 1 μ)
    (count : ℕ) :
    ∑ k ∈ Finset.range count, μ.real {a | (k + 1 : ℝ) < ‖f a‖} ≤ ‖f‖ := by
  let level (k : ℕ) : Set α := {a | (k + 1 : ℝ) < ‖f a‖}
  have hmeas (k) : MeasurableSet (level k) :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable.norm
  have hint (k) : Integrable ((level k).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hmeas k)
  have hbound := integral_mono
    (integrable_finsetSum (Finset.range count) (fun k _ ↦ hint k))
    (memLp_one_iff_integrable.mp (Lp.memLp f)).norm
    (fun a ↦ by
      simpa only [Set.indicator, level, Set.mem_ofPred_eq] using
        sum_threshold_indicators_le (norm_nonneg (f a)) count)
  rw [integral_finsetSum _ (fun k _ ↦ hint k)] at hbound
  simpa only [integral_indicator (hmeas _), integral_const, smul_eq_mul, mul_one,
    measureReal_restrict_apply_univ, ← L1.norm_eq_integral_norm, level] using hbound

/-- Let `μ` be a finite measure and let `(fₙ)` be a norm-bounded sequence in
real `L¹(μ)`. Suppose that for each `k : ℕ`, the measures of the sets
`{a | |fₙ(a)| > k}` converge as `n → ∞` to a nonnegative real number
`limit k`. Then the series `∑ k, limit k` converges. -/
private lemma summable_distribution_limit [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} (hbounded : Bornology.IsBounded (Set.range f))
    {distributionLimit : ℕ → ℝ} (hpos : ∀ k, 0 ≤ distributionLimit k)
    (hlim : ∀ k : ℕ, Tendsto (fun n ↦ μ.real {a | (k : ℝ) < ‖f n a‖})
      atTop (𝓝 (distributionLimit k))) : Summable distributionLimit := by
  obtain ⟨bound, hbound⟩ := hbounded.exists_norm_le
  apply (summable_nat_add_iff 1).mp
  refine summable_of_sum_range_le (c := bound) (fun k ↦ hpos (k + 1)) ?_
  intro count
  refine le_of_tendsto' (tendsto_finsetSum (Finset.range count) (fun k _ ↦ hlim (k + 1))) ?_
  intro n
  have hsum := sum_distribution_le_norm (f n) count
  simp only [Nat.cast_add, Nat.cast_one] at *
  exact hsum.trans (hbound (f n) (Set.mem_range_self n))

/-- Let `μ` be a finite measure and let `(fₙ)` be a sequence in real `L¹(μ)`.
Suppose that for each `k : ℕ`, the measures of the sets `{a | |fₙ(a)| > k}`
converge as `n → ∞` to `distributionLimit k`. Then `distributionLimit` is
nonincreasing: if `k ≤ ℓ`, then `distributionLimit ℓ ≤ distributionLimit k`. -/
private lemma antitone_distribution_limit [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} {distributionLimit : ℕ → ℝ}
    (hlim : ∀ k : ℕ, Tendsto (fun n ↦ μ.real {a | (k : ℝ) < ‖f n a‖})
      atTop (𝓝 (distributionLimit k))) : Antitone distributionLimit := by
  intro i j hij
  refine le_of_tendsto_of_tendsto (hlim j) (hlim i) (Eventually.of_forall ?_)
  intro n
  exact measureReal_mono (fun a (ha : (j : ℝ) < ‖f n a‖) ↦
    lt_of_le_of_lt (Nat.cast_le.mpr hij : (i : ℝ) ≤ j) ha)

/-- Let `μ` be a finite measure and let `(fₙ)` be a norm-bounded sequence in
real `L¹(μ)`. Suppose that for each `k : ℕ`, the measures of the sets
`{a | |fₙ(a)| > k}` converge as `n → ∞` to a nonnegative real number
`distributionLimit k`. Then `2^i * distributionLimit (2^i) → 0` as `i → ∞`. -/
private lemma tendsto_dyadic_distribution_limit [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} (hbounded : Bornology.IsBounded (Set.range f))
    {distributionLimit : ℕ → ℝ} (hpos : ∀ k, 0 ≤ distributionLimit k)
    (hlim : ∀ k : ℕ, Tendsto (fun n ↦ μ.real {a | (k : ℝ) < ‖f n a‖})
      atTop (𝓝 (distributionLimit k))) :
    Tendsto (fun n ↦ (2 : ℝ) ^ n * distributionLimit (2 ^ n)) atTop (𝓝 0) := by
  exact ((summable_condensed_iff_of_nonneg hpos
    (fun _ _ _ hij ↦ antitone_distribution_limit hlim hij)).mpr
      (summable_distribution_limit hbounded hpos hlim)).tendsto_atTop_zero

/-- Suppose that for each `k : ℕ`, the measures of the sets `{a | |fₘ(a)| > k}`
converge to `distributionLimit k` as `m → ∞`. Fix `n : ℕ`. Beyond any given
starting index, one can choose a single index `m` such that, for every
`k ≤ 2^n`, the measure of `{a | |fₘ(a)| > k}` is strictly less than
`distributionLimit k + 4⁻ⁿ`. -/
private lemma exists_next_distribution_bound {f : ℕ → Lp ℝ 1 μ}
    {distributionLimit : ℕ → ℝ}
    (hlim : ∀ k : ℕ, Tendsto (fun index ↦ μ.real {a | (k : ℝ) < ‖f index a‖})
      atTop (𝓝 (distributionLimit k))) (n start : ℕ) :
    ∃ index > start, ∀ k : ℕ, k ≤ 2 ^ n →
      μ.real {a | (k : ℝ) < ‖f index a‖} < distributionLimit k + ((4 : ℝ) ^ n)⁻¹ := by
  have hsmall : ∀ᶠ index in atTop, ∀ k ∈ Set.Iic (2 ^ n : ℕ),
      μ.real {a | (k : ℝ) < ‖f index a‖} < distributionLimit k + ((4 : ℝ) ^ n)⁻¹ := by
    refine (eventually_all_finite (Set.finite_Iic _)).mpr fun k _ ↦ ?_
    exact (tendsto_order.mp (hlim k)).2 _ (lt_add_of_pos_right _ (by positivity))
  obtain ⟨index, hindex, hsmall⟩ := ((eventually_gt_atTop start).and hsmall).exists
  exact ⟨index, hindex, hsmall⟩

/-- Suppose that for each `k : ℕ`, the measures of the sets `{a | |fₘ(a)| > k}`
converge to `distributionLimit k` as `m → ∞`. Then there is a subsequence
`(f_{mₙ})` such that, for every `n` and every `k : ℕ` with `k ≤ 2^n`, the
measure of `{a | |f_{mₙ}(a)| > k}` is strictly less than
`distributionLimit k + 4⁻ⁿ`. -/
private lemma exists_subseq_distribution_bound {f : ℕ → Lp ℝ 1 μ}
    {distributionLimit : ℕ → ℝ}
    (hlim : ∀ k : ℕ, Tendsto (fun index ↦ μ.real {a | (k : ℝ) < ‖f index a‖})
      atTop (𝓝 (distributionLimit k))) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∀ n k : ℕ, k ≤ 2 ^ n →
      μ.real {a | (k : ℝ) < ‖f (subseq n) a‖} <
        distributionLimit k + ((4 : ℝ) ^ n)⁻¹ := by
  choose next hnext hsmall using exists_next_distribution_bound hlim
  let indices : ℕ → ℕ := Nat.rec 0 next
  let subseq : ℕ → ℕ := fun n ↦ indices (n + 1)
  refine ⟨subseq, strictMono_nat_of_lt_succ (fun n ↦ ?_), fun n ↦ ?_⟩
  · exact hnext (n + 1) (indices (n + 1))
  · exact hsmall n (indices n)

/-- Let `threshold` and `value` be real numbers, and let `count : ℕ`.
Suppose `value ≤ threshold + count`. For each `j = 0, …, count - 1`,
add `1` if `threshold + j < value` and add `0` otherwise.
Then `value` is at most `threshold` plus the sum of these contributions. -/
private lemma value_le_threshold_add_sum {value threshold : ℝ} (count : ℕ)
    (hvalue : value ≤ threshold + count) :
    value ≤ threshold +
      ∑ k ∈ Finset.range count, (if threshold + (k : ℝ) < value then 1 else 0) := by
  induction count with
  | zero => simpa using hvalue
  | succ count ih =>
    rw [Finset.sum_range_succ]
    by_cases hlt : threshold + (count : ℝ) < value
    · have hsum :
          ∑ k ∈ Finset.range count, (if threshold + (k : ℝ) < value then 1 else 0) =
            (count : ℝ) := by
        calc
          _ = ∑ _k ∈ Finset.range count, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ite_eq_left ?_
            exact lt_of_le_of_lt
              (add_le_add le_rfl (Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hk))))
              hlt
          _ = count := by simp
      rw [hsum, ite_eq_left hlt]
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hvalue
    · simpa only [ite_eq_right hlt, add_zero] using ih (le_of_not_gt hlt)

/-- Let `lower ≤ upper` be natural numbers. Keep `value` if
`lower < value ≤ upper`, and replace it by zero otherwise. The result is
at most the sum of two contributions: `lower` if `lower < value` (zero
otherwise), and `1` for each integer `k` with `lower ≤ k < upper` and
`k < value`. -/
private lemma truncated_value_le_layers (value : ℝ) {lower upper : ℕ}
    (hle : lower ≤ upper) :
    (if (lower : ℝ) < value ∧ value ≤ upper then value else 0) ≤
      (if (lower : ℝ) < value then (lower : ℝ) else 0) +
        ∑ k ∈ Finset.range (upper - lower),
          (if (lower : ℝ) + k < value then 1 else 0) := by
  by_cases hvalue : (lower : ℝ) < value ∧ value ≤ upper
  · rw [ite_eq_left hvalue, ite_eq_left hvalue.1]
    apply value_le_threshold_add_sum
    simpa only [Nat.cast_sub hle, add_sub_cancel] using hvalue.2
  · rw [ite_eq_right hvalue]
    exact add_nonneg (by split_ifs <;> positivity)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

/-- Let `μ` be a finite measure, let `f ∈ L¹(μ)`, and let `lower ≤ upper`
be natural numbers. The integral of `|f|` over `{a | lower < |f(a)| ≤ upper}`
is at most `lower` times the measure of `{a | |f(a)| > lower}`, plus the sum
of the measures of `{a | |f(a)| > k}` over `lower ≤ k < upper`. -/
private lemma integral_truncated_tail_le_layers [IsFiniteMeasure μ] (f : Lp ℝ 1 μ)
    {lower upper : ℕ} (hle : lower ≤ upper) :
    ∫ a in {a | (lower : ℝ) < ‖f a‖ ∧ ‖f a‖ ≤ upper}, ‖f a‖ ∂μ ≤
      (lower : ℝ) * μ.real {a | (lower : ℝ) < ‖f a‖} +
        ∑ k ∈ Finset.range (upper - lower), μ.real {a | ((lower + k : ℕ) : ℝ) < ‖f a‖} := by
  let level (k : ℕ) : Set α := {a | (k : ℝ) < ‖f a‖}
  have hmeas (k) : MeasurableSet (level k) :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable.norm
  have htail : MeasurableSet {a | (lower : ℝ) < ‖f a‖ ∧ ‖f a‖ ≤ upper} :=
    (hmeas lower).inter
      (measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const)
  have hfirst := (integrable_const (μ := μ) (lower : ℝ)).indicator (hmeas lower)
  have hint (k) : Integrable ((level (lower + k)).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hmeas (lower + k))
  have hsum := integrable_finsetSum (Finset.range (upper - lower)) (fun k _ ↦ hint k)
  have hbound := integral_mono
    ((memLp_one_iff_integrable.mp (Lp.memLp f)).norm.indicator htail)
    (hfirst.add hsum) (fun a ↦ by
      simpa only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq, level, Nat.cast_add] using
        truncated_value_le_layers (‖f a‖) hle)
  simp only [Pi.add_apply] at hbound
  rw [integral_add hfirst hsum, integral_finsetSum _ (fun k _ ↦ hint k)] at hbound
  simpa only [integral_indicator htail, integral_indicator (hmeas _), integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, mul_one, one_mul, mul_comm, level] using hbound

/-- Let `lower ≤ upper` be natural numbers and let `limit` be a nonnegative
summable sequence. Suppose `distribution k ≤ limit k + error` for every
`k ≤ upper`, where `error : ℝ`. Then `lower * distribution lower` plus the
sum of `distribution k` over `lower ≤ k < upper` is at most
`lower * limit lower` plus the sum of `limit k` over `k ≥ lower`,
plus `upper * error`. -/
private lemma layer_sum_le_series_tail {distribution limit : ℕ → ℝ} {error : ℝ}
    (hpos : ∀ k, 0 ≤ limit k) (hsummable : Summable limit)
    {lower upper : ℕ} (hle : lower ≤ upper)
    (hbound : ∀ k ≤ upper, distribution k ≤ limit k + error) :
    (lower : ℝ) * distribution lower +
        ∑ k ∈ Finset.range (upper - lower), distribution (lower + k) ≤
      (lower : ℝ) * limit lower + (∑' k, limit (lower + k)) + upper * error := by
  have hshift : Summable (fun k ↦ limit (lower + k)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff lower).mpr hsummable
  have htail := hshift.sum_le_tsum (Finset.range (upper - lower)) (fun k _ ↦ hpos _)
  calc
    _ ≤ (lower : ℝ) * (limit lower + error) +
        ∑ k ∈ Finset.range (upper - lower), (limit (lower + k) + error) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (hbound lower hle) (by positivity))
        (Finset.sum_le_sum fun k hk ↦ hbound (lower + k) ?_)
      have hklt := Finset.mem_range.mp hk
      omega
    _ = (lower : ℝ) * limit lower +
        (∑ k ∈ Finset.range (upper - lower), limit (lower + k)) + upper * error := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hle]
      ring
    _ ≤ _ := add_le_add (add_le_add le_rfl htail) le_rfl

/-- Let `μ` be a finite measure and let `(fₙ)` be a sequence in real `L¹(μ)`.
Let `limit` be a nonnegative summable sequence. Suppose that for each `n`
and each natural number `k ≤ 2^n`, the measure of `{a | |fₙ(a)| > k}` is
less than `limit k + 4⁻ⁿ`. Then for every `i ≤ n`, the integral of `|fₙ|`
over `{a | 2^i < |fₙ(a)| ≤ 2^n}` is at most `2^i * limit (2^i)` plus
the sum of `limit k` over `k ≥ 2^i`, plus `2⁻ⁱ`. -/
private lemma integral_dyadic_tail_le [IsFiniteMeasure μ] {f : ℕ → Lp ℝ 1 μ}
    {limit : ℕ → ℝ} (hpos : ∀ k, 0 ≤ limit k) (hsummable : Summable limit)
    (hbound : ∀ n k : ℕ, k ≤ 2 ^ n →
      μ.real {a | (k : ℝ) < ‖f n a‖} < limit k + ((4 : ℝ) ^ n)⁻¹)
    {i n : ℕ} (hin : i ≤ n) :
    ∫ a in {a | (2 : ℝ) ^ i < ‖f n a‖ ∧ ‖f n a‖ ≤ (2 : ℝ) ^ n}, ‖f n a‖ ∂μ ≤
      (2 : ℝ) ^ i * limit (2 ^ i) + (∑' k, limit (2 ^ i + k)) + ((2 : ℝ) ^ i)⁻¹ := by
  have hpow : (2 : ℕ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hin
  have hlayers := (integral_truncated_tail_le_layers (f n) hpow).trans
    (layer_sum_le_series_tail hpos hsummable hpow (fun k hk ↦ (hbound n k hk).le))
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hlayers
  have herror : (2 : ℝ) ^ n * ((4 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ i)⁻¹ := by
    calc
      _ = ((2 : ℝ) ^ n)⁻¹ := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        field_simp
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hin)
  exact hlayers.trans (add_le_add le_rfl herror)

/-- Let `μ` be a finite measure and let `(fₙ)` be a sequence in real `L¹(μ)`.
Suppose `limit` is a nonnegative summable sequence with
`2^i * limit (2^i) → 0` as `i → ∞`, and that for every `n` and every
`k : ℕ` with `k ≤ 2^n`, the measure of `{a | |fₙ(a)| > k}` is less than
`limit k + 4⁻ⁿ`. Then for every `ε > 0`, there is an `i : ℕ` such that
for every `n`, the integral of `|fₙ|` over `{a | 2^i < |fₙ(a)| ≤ 2^n}`
is less than `ε`. -/
private lemma exists_uniform_dyadic_tail_bound [IsFiniteMeasure μ] {f : ℕ → Lp ℝ 1 μ}
    {limit : ℕ → ℝ} (hpos : ∀ k, 0 ≤ limit k) (hsummable : Summable limit)
    (hdyadic : Tendsto (fun i ↦ (2 : ℝ) ^ i * limit (2 ^ i)) atTop (𝓝 0))
    (hbound : ∀ n k : ℕ, k ≤ 2 ^ n →
      μ.real {a | (k : ℝ) < ‖f n a‖} < limit k + ((4 : ℝ) ^ n)⁻¹)
    {ε : ℝ} (hε : 0 < ε) : ∃ i : ℕ, ∀ n : ℕ,
      ∫ a in {a | (2 : ℝ) ^ i < ‖f n a‖ ∧ ‖f n a‖ ≤ (2 : ℝ) ^ n}, ‖f n a‖ ∂μ ≤ ε := by
  have htail : Tendsto (fun i : ℕ ↦ ∑' k, limit (2 ^ i + k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_comm] using (tendsto_sum_nat_add limit).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ)))
  have herror : Tendsto (fun i : ℕ ↦ ((2 : ℝ) ^ i)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num))
  have htotal := (hdyadic.add htail).add herror
  simp only [add_zero] at htotal
  obtain ⟨i, hi⟩ := ((tendsto_order.mp htotal).2 ε hε).exists
  refine ⟨i, fun n ↦ ?_⟩
  by_cases hin : i ≤ n
  · exact (integral_dyadic_tail_le hpos hsummable hbound hin).trans hi.le
  · have hpow : (2 : ℝ) ^ n ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hempty : {a | (2 : ℝ) ^ i < ‖f n a‖ ∧ ‖f n a‖ ≤ (2 : ℝ) ^ n} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false, not_and]
      exact fun ha hb ↦ (not_lt_of_ge (hb.trans hpow)) ha
    simpa only [hempty, setIntegral_empty] using hε.le

omit [MeasurableSpace α] in
/-- Let `f : α → ℝ` and define `low : α → ℝ` by `low x = f x` when
`|f x| ≤ upper` and `low x = 0` otherwise. Assume `lower < cutoff`.
For each `a : α`, compare `|low a|`, taken to be zero when `|low a| < cutoff`,
with `|f a|`, taken to be zero unless `lower < |f a| ≤ upper`.
The first quantity is at most the second. -/
private lemma norm_high_truncation_le (f : α → ℝ) (lower upper : ℝ)
    (cutoff : ℝ≥0) (hcutoff : lower < cutoff) (a : α) :
    let low := {x | ‖f x‖ ≤ upper}.indicator f
    ‖{x | cutoff ≤ ‖low x‖₊}.indicator low a‖ ≤
      ‖{x | lower < ‖f x‖ ∧ ‖f x‖ ≤ upper}.indicator f a‖ := by
  dsimp only
  by_cases hu : ‖f a‖ ≤ upper
  · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left hu]
    by_cases hc : cutoff ≤ ‖f a‖₊
    · have hlower : lower < ‖f a‖ := hcutoff.trans_le (by exact_mod_cast hc)
      rw [ite_eq_left hc, ite_eq_left ⟨hlower, hu⟩]
    · rw [ite_eq_right hc, _root_.norm_zero]
      exact norm_nonneg _
  · have htail : ¬ (lower < ‖f a‖ ∧ ‖f a‖ ≤ upper) := fun h ↦ hu h.2
    simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_right hu, ite_eq_right htail,
      ite_self, le_refl]

/-- Let `μ` be a measure and let `f ∈ L¹(μ)`. Define `low : α → ℝ` by
`low x = f x` when `|f x| ≤ upper` and `low x = 0` otherwise.
If `lower < cutoff`, then the integral of `|low|` over
`{x | cutoff ≤ |low x|}` is at most the integral of `|f|`
over `{x | lower < |f x| ≤ upper}`. -/
private lemma eLpNorm_high_truncation_le (f : Lp ℝ 1 μ) (lower upper : ℝ)
    (cutoff : ℝ≥0) (hcutoff : lower < cutoff) :
    let low := {x | ‖f x‖ ≤ upper}.indicator (⇑f)
    eLpNorm ({x | cutoff ≤ ‖low x‖₊}.indicator low) 1 μ ≤
      ENNReal.ofReal (∫ a in {a | lower < ‖f a‖ ∧ ‖f a‖ ≤ upper}, ‖f a‖ ∂μ) := by
  let low := {x | ‖f x‖ ≤ upper}.indicator (⇑f)
  have hupper : MeasurableSet {x | ‖f x‖ ≤ upper} :=
    measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const
  have hlow : StronglyMeasurable low := (Lp.stronglyMeasurable f).indicator hupper
  have hhigh : MeasurableSet {x | cutoff ≤ ‖low x‖₊} :=
    measurableSet_le measurable_const hlow.measurable.nnnorm
  have htail : MeasurableSet {x | lower < ‖f x‖ ∧ ‖f x‖ ≤ upper} :=
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable.norm).inter hupper
  have hint := (memLp_one_iff_integrable.mp (Lp.memLp f)).indicator htail
  calc
    _ ≤ eLpNorm ({x | lower < ‖f x‖ ∧ ‖f x‖ ≤ upper}.indicator (⇑f)) 1 μ :=
      eLpNorm_mono (hlow.indicator hhigh).aestronglyMeasurable
        (norm_high_truncation_le (⇑f) lower upper cutoff hcutoff)
    _ = _ := by
      rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm hint]
      simp only [norm_indicator_eq_indicator_norm, integral_indicator htail]

/-- Let `μ` be a finite measure and let `(fₙ)` be a sequence in real
`L¹(μ)`. Suppose `limit : ℕ → ℝ` is nonnegative and summable, with
`2^i * limit (2^i) → 0` as `i → ∞`. Assume that for every `n` and every
natural number `k ≤ 2^n`, the measure of `{x | |fₙ(x)| > k}` is less than
`limit k + 4⁻ⁿ`. Then the sequence defined by keeping `fₙ` on
`{x | |fₙ(x)| ≤ 2^n}` and setting it to zero elsewhere is uniformly
integrable. -/
private lemma uniformIntegrable_dyadic_truncations [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} {limit : ℕ → ℝ} (hpos : ∀ k, 0 ≤ limit k)
    (hsummable : Summable limit)
    (hdyadic : Tendsto (fun i ↦ (2 : ℝ) ^ i * limit (2 ^ i)) atTop (𝓝 0))
    (hbound : ∀ n k : ℕ, k ≤ 2 ^ n →
      μ.real {a | (k : ℝ) < ‖f n a‖} < limit k + ((4 : ℝ) ^ n)⁻¹) :
    UniformIntegrable (fun n ↦ {a | ‖f n a‖ ≤ (2 : ℝ) ^ n}.indicator (⇑(f n))) 1 μ := by
  refine uniformIntegrable_of le_rfl (by norm_num) (fun n ↦ ?_) ?_
  · exact ((Lp.stronglyMeasurable (f n)).indicator
      (measurableSet_le (Lp.stronglyMeasurable (f n)).measurable.norm
        measurable_const)).aestronglyMeasurable
  · intro ε hε
    obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
    obtain ⟨i, hi⟩ := exists_uniform_dyadic_tail_bound hpos hsummable hdyadic hbound hrpos
    let cutoff : ℝ≥0 := ⟨(2 : ℝ) ^ i + 1, by positivity⟩
    refine ⟨cutoff, fun n ↦ ?_⟩
    have hcutoff : (2 : ℝ) ^ i < cutoff := lt_add_one _
    exact (eLpNorm_high_truncation_le (f n) _ _ cutoff hcutoff).trans
      ((ENNReal.ofReal_le_ofReal (hi n)).trans (by
        simpa only [ENNReal.ofReal_coe_nnreal] using hrε.le))

/-- Let `μ` be a finite measure and let `(fₙ)` be a norm-bounded sequence in
real `L¹(μ)`. Suppose that for every `ε > 0` there is a `δ > 0` such that
`∫ x in A, |fₙ(x)| ∂μ < ε` for every `n` and every measurable set `A`
with `μ A < δ`. Then the set `{fₙ | n ∈ ℕ}` is almost order bounded. -/
private lemma almostOrderBounded_range_of_unifIntegrable [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} (hbounded : Bornology.IsBounded (Set.range f))
    (hf : UnifIntegrable (fun n ↦ ⇑(f n)) 1 μ) : AlmostOrderBounded (Set.range f) := by
  choose index hindex using fun g : Set.range f ↦ g.2
  apply (almostOrderBounded_iff_unifIntegrable hbounded).mpr
  refine (hf.comp index).ae_eq fun g ↦ ?_
  change ⇑(f (index g)) =ᵐ[μ] ⇑g.1
  rw [hindex g]

/-- Let `μ` be a finite measure and let `(fₙ)` be a sequence in real `L¹(μ)`.
Suppose there is a summable sequence `limit : ℕ → ℝ` such that, for every
`n` and every `k ≤ 2^n`, the measure of `{x | |fₙ(x)| > k}` is less than
`limit k + 4⁻ⁿ`. For each `n`, let `highₙ` agree with `fₙ` on
`{x | |fₙ(x)| > 2^n}` and be zero elsewhere. Then `(highₙ)` converges to
zero in measure. -/
private lemma tendstoInMeasure_dyadic_high [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} {limit : ℕ → ℝ} (hsummable : Summable limit)
    (hbound : ∀ n k : ℕ, k ≤ 2 ^ n →
      μ.real {a | (k : ℝ) < ‖f n a‖} < limit k + ((4 : ℝ) ^ n)⁻¹) :
    TendstoInMeasure μ
      (fun n ↦ {a | (2 : ℝ) ^ n < ‖f n a‖}.indicator (⇑(f n))) atTop 0 := by
  have hlimit : Tendsto (fun n : ℕ ↦ limit (2 ^ n)) atTop (𝓝 0) :=
    hsummable.tendsto_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ)))
  have herror : Tendsto (fun n : ℕ ↦ ((4 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (4 : ℝ)⁻¹) (by norm_num))
  have hmeasure : Tendsto (fun n ↦ μ.real {a | (2 : ℝ) ^ n < ‖f n a‖}) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [add_zero] using hlimit.add herror)
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hbound n (2 ^ n) le_rfl).le
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hmeasure
  refine measureReal_mono fun a ha ↦ ?_
  by_contra hnot
  have hz : {a | (2 : ℝ) ^ n < ‖f n a‖}.indicator (⇑(f n)) a = 0 :=
    Set.indicator_of_notMem hnot _
  have hcontra : ε ≤ 0 := by
    simpa only [Set.mem_ofPred_eq, hz, Pi.zero_apply, sub_zero, _root_.norm_zero] using ha
  exact (not_le_of_gt hε) hcontra

/-- Let `μ` be a measure and let `(fₙ)` be a sequence in real `L¹(μ)`.
There exist sequences `(highₙ)` and `(lowₙ)` in `L¹(μ)` such that, for every `n`,
`highₙ` agrees almost everywhere with `fₙ` on `{x | |fₙ(x)| > 2^n}` and
is zero almost everywhere outside that set. Likewise, `lowₙ` agrees almost
everywhere with `fₙ` on `{x | |fₙ(x)| ≤ 2^n}` and is zero almost everywhere
outside that set. -/
private lemma exists_dyadic_truncations (f : ℕ → Lp ℝ 1 μ) :
    ∃ high low : ℕ → Lp ℝ 1 μ,
      (∀ n, ⇑(high n) =ᵐ[μ] {a | (2 : ℝ) ^ n < ‖f n a‖}.indicator (⇑(f n))) ∧
      ∀ n, ⇑(low n) =ᵐ[μ] {a | ‖f n a‖ ≤ (2 : ℝ) ^ n}.indicator (⇑(f n)) := by
  have hhigh (n) : MemLp ({a | (2 : ℝ) ^ n < ‖f n a‖}.indicator (⇑(f n))) 1 μ :=
    (Lp.memLp (f n)).indicator
      ((measurableSet_lt measurable_const
        (Lp.stronglyMeasurable (f n)).measurable.norm).nullMeasurableSet)
  have hlow (n) : MemLp ({a | ‖f n a‖ ≤ (2 : ℝ) ^ n}.indicator (⇑(f n))) 1 μ :=
    (Lp.memLp (f n)).indicator
      ((measurableSet_le (Lp.stronglyMeasurable (f n)).measurable.norm
        measurable_const).nullMeasurableSet)
  exact ⟨fun n ↦ (hhigh n).toLp _, fun n ↦ (hlow n).toLp _,
    fun n ↦ MemLp.coeFn_toLp _, fun n ↦ MemLp.coeFn_toLp _⟩

/-- Let `μ` be a measure and let `(fₙ)` be a sequence in real `L¹(μ)`.
For each `n`, let `highₙ` and `lowₙ` be the restrictions of `fₙ` to
`{x | |fₙ(x)| > 2^n}` and `{x | |fₙ(x)| ≤ 2^n}`, respectively, extended
by zero outside their defining sets. Then `fₙ = highₙ + lowₙ` in `L¹(μ)`,
the two terms are disjoint, and their moduli are both bounded by `|fₙ|`. -/
private lemma dyadic_truncation_properties {f high low : ℕ → Lp ℝ 1 μ}
    (hhigh : ∀ n, ⇑(high n) =ᵐ[μ]
      {a | (2 : ℝ) ^ n < ‖f n a‖}.indicator (⇑(f n)))
    (hlow : ∀ n, ⇑(low n) =ᵐ[μ]
      {a | ‖f n a‖ ≤ (2 : ℝ) ^ n}.indicator (⇑(f n))) :
    (∀ n, f n = high n + low n) ∧ ∀ n, IsVLDisjoint (high n) (low n) := by
  constructor
  · intro n
    apply Lp.ext
    filter_upwards [hhigh n, hlow n, coeFn_add (high n) (low n)] with a hha hla hadd
    rw [hadd, Pi.add_apply, hha, hla]
    by_cases ha : (2 : ℝ) ^ n < ‖f n a‖
    · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_left ha,
        ite_eq_right (not_le.mpr ha), add_zero]
    · simp only [Set.indicator, Set.mem_ofPred_eq, ite_eq_right ha,
        ite_eq_left (le_of_not_gt ha), zero_add]
  · intro n
    apply isVLDisjoint_iff_ae.mpr
    filter_upwards [hhigh n, hlow n] with a hha hla
    rw [hha, hla]
    by_cases ha : (2 : ℝ) ^ n < ‖f n a‖
    · exact Or.inr (Set.indicator_of_notMem
        (s := {a | ‖f n a‖ ≤ (2 : ℝ) ^ n}) (not_le.mpr ha) _)
    · exact Or.inl (Set.indicator_of_notMem
        (s := {a | (2 : ℝ) ^ n < ‖f n a‖}) ha _)

/-- Let `μ` be a measure and let `(fₙ)` and `(gₙ)` be sequences in real
`L¹(μ)`. If `(fₙ)` is norm bounded and `|gₙ| ≤ |fₙ|` for every `n`, then
`(gₙ)` is norm bounded. -/
private lemma isBounded_range_of_abs_le {f g : ℕ → Lp ℝ 1 μ}
    (hbounded : Bornology.IsBounded (Set.range f)) (hdom : ∀ n, |g n| ≤ |f n|) :
    Bornology.IsBounded (Set.range g) := by
  obtain ⟨bound, hbound⟩ := hbounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨bound, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (norm_le_norm_of_abs_le_abs (hdom n)).trans (hbound (f n) (Set.mem_range_self n))

/-- Let `μ` be a measure and let `(fₙ)` be a sequence in real `L¹(μ)` with
`‖fₙ‖₁ → 0`. Then for every `ε > 0`, there is a `δ > 0` such that
`∫ x in A, |fₙ(x)| ∂μ < ε` for every `n` and every measurable set `A`
with `μ A < δ`. -/
private lemma unifIntegrable_of_tendsto_zero {f : ℕ → Lp ℝ 1 μ}
    (hf : Tendsto f atTop (𝓝 0)) : UnifIntegrable (fun n ↦ ⇑(f n)) 1 μ := by
  refine unifIntegrable_of_tendsto_Lp_zero le_rfl (by norm_num) (fun n ↦ Lp.memLp (f n)) ?_
  have hnorm := (tendsto_Lp_iff_tendsto_eLpNorm f (0 : α → ℝ) MemLp.zero).mp
    (by simpa only [MemLp.toLp_zero] using hf)
  simpa only [sub_zero] using hnorm

/-- Let `μ` be a finite measure and let `(fₙ)` be a norm-bounded sequence in
real `L¹(μ)`. Suppose `limit : ℕ → ℝ` is nonnegative and summable, with
`2^i * limit (2^i) → 0` as `i → ∞`. Assume that for every `n` and every
`k : ℕ` with `k ≤ 2^n`, the measure of `{x | |fₙ(x)| > k}` is less than
`limit k + 4⁻ⁿ`. Then there exist a subsequence `(f_{nⱼ})` and sequences `(gⱼ)`
and `(hⱼ)` in `L¹(μ)` such that `f_{nⱼ} = gⱼ + hⱼ` for every `j`.
The sequence `(gⱼ)` is pairwise disjoint, the range of `(hⱼ)` is
almost order bounded, and `gⱼ` and `hⱼ` are disjoint for every `j`. -/
private lemma exists_splitting_of_distribution_bounds [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} (hbounded : Bornology.IsBounded (Set.range f))
    {limit : ℕ → ℝ} (hpos : ∀ k, 0 ≤ limit k) (hsummable : Summable limit)
    (hdyadic : Tendsto (fun i ↦ (2 : ℝ) ^ i * limit (2 ^ i)) atTop (𝓝 0))
    (hbound : ∀ n k : ℕ, k ≤ 2 ^ n →
      μ.real {a | (k : ℝ) < ‖f n a‖} < limit k + ((4 : ℝ) ^ n)⁻¹) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∃ g h : ℕ → Lp ℝ 1 μ,
      (∀ n, f (subseq n) = g n + h n) ∧
      Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) ∧
      AlmostOrderBounded (Set.range h) ∧ ∀ n, IsVLDisjoint (g n) (h n) := by
  obtain ⟨high, low, hhigh, hlow⟩ := exists_dyadic_truncations f
  obtain ⟨hsum, hdisj⟩ := dyadic_truncation_properties hhigh hlow
  have hhighbounded : Bornology.IsBounded (Set.range high) := by
    refine isBounded_range_of_abs_le hbounded fun n ↦ ?_
    rw [hsum n, abs_add_of_isVLDisjoint (hdisj n)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hhighlim := (tendstoInMeasure_dyadic_high hsummable hbound).congr_left
    (fun n ↦ (hhigh n).symm)
  have hlowUI := (uniformIntegrable_dyadic_truncations hpos hsummable hdyadic hbound).1.ae_eq
    (fun n ↦ (hlow n).symm)
  obtain ⟨subseq, hsubseq, g, error, hgsum, hg, herror, hge⟩ :=
    exists_disjoint_subseq_of_tendstoInMeasure hhighbounded hhighlim
  let remainder : ℕ → Lp ℝ 1 μ := fun n ↦ error n + low (subseq n)
  have htotal (n) : f (subseq n) = g n + remainder n := by
    rw [hsum (subseq n), hgsum n]
    exact add_assoc _ _ _
  have htotaldisj (n) : IsVLDisjoint (g n) (remainder n) := by
    refine (hge n).add_right ((hdisj (subseq n)).mono_left ?_)
    rw [hgsum n, abs_add_of_isVLDisjoint (hge n)]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hrembounded : Bornology.IsBounded (Set.range remainder) := by
    refine isBounded_range_of_abs_le
      (hbounded.subset (Set.range_comp_subset_range subseq f)) fun n ↦ ?_
    change |remainder n| ≤ |f (subseq n)|
    rw [htotal n, abs_add_of_isVLDisjoint (htotaldisj n)]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hremUI : UnifIntegrable (fun n ↦ ⇑(remainder n)) 1 μ := by
    refine ((unifIntegrable_of_tendsto_zero herror).add (hlowUI.comp subseq) le_rfl).ae_eq
      fun n ↦ ?_
    exact (coeFn_add (error n) (low (subseq n))).symm
  exact ⟨subseq, hsubseq, g, remainder, htotal, hg,
    almostOrderBounded_range_of_unifIntegrable hrembounded hremUI, htotaldisj⟩

/-- Let `μ` be a finite measure and let `(fₙ)` be a norm-bounded sequence in
real `L¹(μ)`. There exist a subsequence `(f_{nⱼ})` and a nonnegative summable
sequence `limit` such that `2^i * limit (2^i) → 0` as `i → ∞`. For every `j`
and every natural number `k ≤ 2^j`, the measure of `{a | |f_{nⱼ}(a)| > k}`
is less than `limit k + 4⁻ʲ`. -/
private lemma exists_subseq_distribution_data [IsFiniteMeasure μ]
    {f : ℕ → Lp ℝ 1 μ} (hbounded : Bornology.IsBounded (Set.range f)) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∃ limit : ℕ → ℝ,
      (∀ k, 0 ≤ limit k) ∧ Summable limit ∧
      Tendsto (fun i ↦ (2 : ℝ) ^ i * limit (2 ^ i)) atTop (𝓝 0) ∧
      ∀ n k : ℕ, k ≤ 2 ^ n →
        μ.real {a | (k : ℝ) < ‖f (subseq n) a‖} < limit k + ((4 : ℝ) ^ n)⁻¹ := by
  obtain ⟨firstSubseq, hfirst, limit, hlimit, hlim⟩ := exists_subseq_distribution_limit f
  have hfirstbounded := hbounded.subset (Set.range_comp_subset_range firstSubseq f)
  have hpos := fun k ↦ (hlimit k).1
  have hsummable := summable_distribution_limit hfirstbounded hpos hlim
  have hdyadic := tendsto_dyadic_distribution_limit hfirstbounded hpos hlim
  obtain ⟨secondSubseq, hsecond, hbound⟩ := exists_subseq_distribution_bound hlim
  exact ⟨firstSubseq ∘ secondSubseq, hfirst.comp hsecond, limit,
    hpos, hsummable, hdyadic, hbound⟩

/-- **Subsequence Splitting Lemma for real `L¹`.**
Let `μ` be a finite measure and let `(fₙ)` be a norm-bounded sequence in real
`L¹(μ)`. There is a subsequence `(f_{nₖ})` and sequences `(gₖ)` and `(hₖ)` in
`L¹(μ)` such that `f_{nₖ} = gₖ + hₖ` for every `k`. The sequence `(gₖ)` is
pairwise disjoint, the range of `(hₖ)` is almost order bounded, and `gₖ` and
`hₖ` are disjoint for every `k`. -/
theorem exists_subsequence_splitting [IsFiniteMeasure μ] {f : ℕ → Lp ℝ 1 μ}
    (hbounded : Bornology.IsBounded (Set.range f)) :
    ∃ subseq : ℕ → ℕ, StrictMono subseq ∧ ∃ g h : ℕ → Lp ℝ 1 μ,
      (∀ n, f (subseq n) = g n + h n) ∧
      Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) ∧
      AlmostOrderBounded (Set.range h) ∧ ∀ n, IsVLDisjoint (g n) (h n) := by
  obtain ⟨firstSubseq, hfirst, limit, hpos, hsummable, hdyadic, hbound⟩ :=
    exists_subseq_distribution_data hbounded
  obtain ⟨secondSubseq, hsecond, g, h, hsum, hg, hh, hgh⟩ :=
    exists_splitting_of_distribution_bounds
      (hbounded.subset (Set.range_comp_subset_range firstSubseq f))
      hpos hsummable hdyadic hbound
  exact ⟨firstSubseq ∘ secondSubseq, hfirst.comp hsecond, g, h, hsum, hg, hh, hgh⟩

end MeasureTheory.Lp
