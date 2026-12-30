/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.AlmostOrderBounded
import BanLat.Examples.Ellp.Schur
import BanLat.KBSpace.C0
import BanLat.OrderContinuous.MeyerNieberg
import BanLat.OrderContinuous.OrderIntervalCompactness
import BanLat.Preliminaries.EberleinSmulian

/-!
# The positive Schur property

A real Banach lattice `X` has the positive Schur property if every sequence of
nonnegative elements of `X` that converges weakly to zero also converges to zero
in norm.

The main theorem shows that `X` has the positive Schur property if and only if,
for every subset `A` of `X`, relative weak compactness of `A` is equivalent to
almost order boundedness of `A`.
-/

open Filter Topology

/-- A real Banach lattice has the positive Schur property if every sequence of
nonnegative elements that converges weakly to zero converges to zero in norm. -/
def HasPositiveSchurProperty (X : Type*) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [BanachLattice X] : Prop :=
  ∀ x : ℕ → X, (∀ n, 0 ≤ x n) →
    Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0) →
    Tendsto x atTop (𝓝 0)

/-- Let `X` be a real Banach lattice. If every almost order bounded subset of
`X` is relatively weakly compact, then `X` has order-continuous norm. -/
private lemma isOrderContinuousNorm_of_almostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X]
    (hcompact : ∀ A : Set X, AlmostOrderBounded A →
      IsCompact (closure (toWeakSpace ℝ X '' A))) : IsOrderContinuousNorm X := by
  apply BanachLattice.isOrderContinuousNorm_iff_isCompact_toWeakSpace_Icc_zero.mpr
  intro u hu
  have hinterval : AlmostOrderBounded (Set.Icc 0 u) := by
    intro ε hε
    refine ⟨u, hu, ?_⟩
    intro x hx
    rw [abs_of_nonneg hx.1, posPart_eq_zero.mpr (sub_nonpos.mpr hx.2), norm_zero]
    exact hε.le
  have h := hcompact (Set.Icc 0 u) hinterval
  rwa [← (convex_Icc (0 : X) u).toWeakSpace_closure ℝ, isClosed_Icc.closure_eq] at h

/-- Let `X` be a real Banach lattice with order-continuous norm, and let `(xₙ)`
be a pairwise disjoint sequence of nonnegative elements of `X`. For every
nonnegative `u : X`, the sequence `(xₙ ⊓ u)` converges to zero in norm. -/
private lemma tendsto_inf_zero_of_disjoint
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] [IsOrderContinuousNorm X]
    {x : ℕ → X} (hx : ∀ n, 0 ≤ x n)
    (hd : Pairwise fun n m ↦ IsVLDisjoint (x n) (x m)) {u : X} (hu : 0 ≤ u) :
    Tendsto (fun n ↦ x n ⊓ u) atTop (𝓝 0) := by
  have hpos (n : ℕ) : 0 ≤ x n ⊓ u := le_inf (hx n) hu
  have hle (n : ℕ) : |x n ⊓ u| ≤ |x n| := by
    rw [abs_of_nonneg (hpos n), abs_of_nonneg (hx n)]
    exact inf_le_left
  apply BanachLattice.disjoint_bddAbove_tendsto_zero
  · exact fun n m h ↦ ((hd h).mono_left (hle n)).mono_right (hle m)
  · refine ⟨u, ?_⟩
    rintro _ ⟨n, rfl⟩
    change |x n ⊓ u| ≤ u
    rw [abs_of_nonneg (hpos n)]
    exact inf_le_right

/-- Let `X` be a real Banach lattice with order-continuous norm, and let `(xₙ)`
be a pairwise disjoint sequence of nonnegative elements of `X`. If the range
of `(xₙ)` is almost order bounded, then `‖xₙ‖ → 0`. -/
private lemma tendsto_zero_of_disjoint_almostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] [IsOrderContinuousNorm X]
    {x : ℕ → X} (hx : ∀ n, 0 ≤ x n)
    (hd : Pairwise fun n m ↦ IsVLDisjoint (x n) (x m))
    (hb : AlmostOrderBounded (Set.range x)) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨u, hu, htail⟩ := hb (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_inf_zero_of_disjoint hx hd hu) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsmall : ‖x n ⊓ u‖ < ε / 2 := by
    simpa only [dist_zero_right] using hN n hn
  have hbound : ‖(x n - u)⁺‖ ≤ ε / 2 := by
    simpa only [abs_of_nonneg (hx n)] using htail (x n) (Set.mem_range_self n)
  rw [dist_zero_right]
  calc
    ‖x n‖ ≤ ‖x n - x n ⊓ u‖ + ‖x n ⊓ u‖ := norm_le_norm_sub_add _ _
    _ = ‖(x n - u)⁺‖ + ‖x n ⊓ u‖ := by rw [sub_inf_eq_posPart]
    _ < ε := by linarith

/-- Let `X` be a real Banach lattice in which a subset is relatively weakly
compact if and only if it is almost order bounded. Then every pairwise
disjoint sequence of nonnegative elements of `X` that converges weakly to
zero also converges to zero in norm. -/
private lemma tendsto_zero_of_disjoint_weak_tendsto_of_compactness_characterization
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X]
    (hcompact : ∀ A : Set X,
      IsCompact (closure (toWeakSpace ℝ X '' A)) ↔ AlmostOrderBounded A)
    {x : ℕ → X} (hx : ∀ n, 0 ≤ x n)
    (hd : Pairwise fun n m ↦ IsVLDisjoint (x n) (x m))
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  let : IsOrderContinuousNorm X :=
    isOrderContinuousNorm_of_almostOrderBounded (fun A ↦ (hcompact A).mpr)
  apply tendsto_zero_of_disjoint_almostOrderBounded hx hd
  apply (hcompact (Set.range x)).mp
  have hr : IsCompact (closure (Set.range fun n ↦ toWeakSpace ℝ X (x n))) :=
    hw.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _)
  rwa [Set.range_comp'] at hr

/-- Let `X` be a real Banach lattice with order-continuous norm, and let `(xₙ)`
be a sequence of nonnegative elements of `X` that converges weakly to zero.
Then `‖xₙ ⊓ u‖ → 0` for every nonnegative `u : X`. -/
private lemma tendsto_inf_zero_of_nonneg_weak_tendsto
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] [IsOrderContinuousNorm X]
    {x : ℕ → X} (hx : ∀ n, 0 ≤ x n)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0))
    {u : X} (hu : 0 ≤ u) : Tendsto (fun n ↦ x n ⊓ u) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hsep⟩ := BanachLattice.exists_positive_interval_strict_functional X u hu
  have ht : Tendsto (fun n ↦ φ (x n)) atTop (𝓝 (φ 0)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip φ).tendsto 0).comp hw
  rw [map_zero] at ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ :=
    BanachLattice.positive_interval_uniform_norm_control X u φ hφ hsep ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  rw [dist_zero_right]
  exact hcontrol _ (le_inf (hx n) hu) inf_le_right
    ((StrongDual.apply_le_apply_of_nonneg hφ inf_le_left).trans_lt hn)

/-- Let `X` be a real Banach lattice with order-continuous norm, and let `(xₙ)`
be a sequence of nonnegative elements of `X` that converges weakly to zero.
Given a finite set `s` of pairs of natural numbers, there exists a pair
`(j, m)` such that for every `(i, n) ∈ s`, we have `i < j`, `n < m`,
and `‖xₙ ⊓ xₘ‖ ≤ 2⁻ⁱ * 2⁻ʲ`. -/
private lemma exists_next_small_overlap
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] [IsOrderContinuousNorm X]
    {x : ℕ → X} (hx : ∀ n, 0 ≤ x n)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0))
    (s : Finset (ℕ × ℕ)) :
    ∃ y : ℕ × ℕ, ∀ z ∈ s, z.1 < y.1 ∧ z.2 < y.2 ∧
      ‖x z.2 ⊓ x y.2‖ ≤ (1 / 2 : ℝ) ^ z.1 * (1 / 2 : ℝ) ^ y.1 := by
  classical
  let k := s.sup Prod.fst + 1
  have hpos (z : ℕ × ℕ) : 0 < (1 / 2 : ℝ) ^ z.1 * (1 / 2 : ℝ) ^ k := by
    positivity
  choose N hN using fun z : ℕ × ℕ ↦ Metric.tendsto_atTop.mp
    (tendsto_inf_zero_of_nonneg_weak_tendsto hx hw (hx z.2)) _ (hpos z)
  let m := max (s.sup Prod.snd + 1) (s.sup N)
  refine ⟨(k, m), fun z hz ↦ ⟨?_, ?_, ?_⟩⟩
  · exact Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hz)
  · exact (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hz)).trans_le
      (le_max_left _ _)
  · have hm : N z ≤ m := (Finset.le_sup (f := N) hz).trans (le_max_right _ _)
    simpa only [dist_zero_right, inf_comm] using (hN z m hm).le

/-- Let `X` be a real Banach lattice with order-continuous norm, and let `(xₙ)`
be a sequence of nonnegative elements of `X` that converges weakly to zero.
Then `(xₙ)` has a subsequence `(yₙ)` such that for every pair of distinct
indices `n` and `m`, `‖yₙ ⊓ yₘ‖ ≤ (1 / 2) ^ n * (1 / 2) ^ m`. -/
private lemma exists_subseq_small_overlap
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] [IsOrderContinuousNorm X]
    {x : ℕ → X} (hx : ∀ n, 0 ≤ x n)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n m, n ≠ m →
      ‖x (φ n) ⊓ x (φ m)‖ ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ m := by
  obtain ⟨f, -, hf⟩ := exists_seq_of_forall_finset_exists (fun _ : ℕ × ℕ ↦ True)
    (fun z y ↦ z.1 < y.1 ∧ z.2 < y.2 ∧
      ‖x z.2 ⊓ x y.2‖ ≤ (1 / 2 : ℝ) ^ z.1 * (1 / 2 : ℝ) ^ y.1)
    (fun s _ ↦ by obtain ⟨y, hy⟩ := exists_next_small_overlap hx hw s; exact ⟨y, trivial, hy⟩)
  have hlabel : StrictMono fun n ↦ (f n).1 := fun _ _ h ↦ (hf _ _ h).1
  have hindex : StrictMono fun n ↦ (f n).2 := fun _ _ h ↦ (hf _ _ h).2.1
  have hpow (n : ℕ) : (1 / 2 : ℝ) ^ (f n).1 ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hlabel.id_le n)
  have hbound (n m : ℕ) (h : n < m) :
      ‖x (f n).2 ⊓ x (f m).2‖ ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ m :=
    (hf n m h).2.2.trans (mul_le_mul (hpow n) (hpow m) (by positivity) (by positivity))
  refine ⟨fun n ↦ (f n).2, hindex, fun n m h ↦ ?_⟩
  rcases lt_or_gt_of_ne h with h | h
  · exact hbound n m h
  · simpa only [inf_comm, mul_comm] using hbound m n h

/-- Let `(xₙ)` be a sequence of nonnegative elements of a real Banach lattice
`X` such that `‖xₙ ⊓ xₘ‖ ≤ (1 / 2) ^ n * (1 / 2) ^ m` whenever `n ≠ m`.
Then there exists a pairwise disjoint sequence `(dₙ)` in `X` such that
`0 ≤ dₙ ≤ xₙ` for every `n` and `‖xₙ - dₙ‖ → 0`. -/
private lemma exists_disjoint_approximation_of_small_overlap
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] {x : ℕ → X} (hx : ∀ n, 0 ≤ x n)
    (hover : ∀ n m, n ≠ m →
      ‖x n ⊓ x m‖ ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ m) :
    ∃ d : ℕ → X, (∀ n, 0 ≤ d n) ∧ (∀ n, d n ≤ x n) ∧
      Pairwise (fun n m ↦ IsVLDisjoint (d n) (d m)) ∧
      Tendsto (fun n ↦ x n - d n) atTop (𝓝 0) := by
  obtain ⟨r, hr, hnorm, hcorr⟩ := BanachLattice.exists_overlap_correction hx
    (by intro n m; positivity) (fun n ↦ summable_geometric_two.mul_left
      ((1 / 2 : ℝ) ^ n)) hover
  refine ⟨fun n ↦ (x n - r n)⁺, fun n ↦ posPart_nonneg _,
    fun n ↦ sup_le (sub_le_self _ (hr n)) (hx n),
    BanachLattice.disjoint_positive_remainders hcorr, ?_⟩
  refine squeeze_zero_norm (a := fun n ↦ (1 / 2 : ℝ) ^ n * 2) (fun n ↦ ?_) ?_
  · calc
      ‖x n - (x n - r n)⁺‖ ≤ ‖r n‖ := by
        simpa only [← posPart_def, posPart_of_nonneg (hx n), sub_sub_cancel] using
          norm_sup_sub_sup_le_norm (x n) (x n - r n) 0
      _ ≤ (1 / 2 : ℝ) ^ n * 2 := by
        simpa only [tsum_mul_left, tsum_geometric_two] using hnorm n
  · have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using ht.mul_const 2

/-- Let `X` be a real Banach lattice with order-continuous norm, and let `(xₙ)`
be a sequence of nonnegative elements of `X` that converges weakly to zero.
Then there exist a subsequence `(yₙ)` of `(xₙ)` and a pairwise disjoint sequence
`(dₙ)` in `X` such that `0 ≤ dₙ ≤ yₙ` for every `n` and `‖yₙ - dₙ‖ → 0`. -/
private lemma exists_disjoint_approximation_of_nonneg_weak_tendsto
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] [IsOrderContinuousNorm X]
    {x : ℕ → X} (hx : ∀ n, 0 ≤ x n)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (d : ℕ → X), StrictMono φ ∧ (∀ n, 0 ≤ d n) ∧
      (∀ n, d n ≤ x (φ n)) ∧ Pairwise (fun n m ↦ IsVLDisjoint (d n) (d m)) ∧
      Tendsto (fun n ↦ x (φ n) - d n) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hover⟩ := exists_subseq_small_overlap hx hw
  obtain ⟨d, hd, hle, hdisj, herr⟩ :=
    exists_disjoint_approximation_of_small_overlap (fun n ↦ hx (φ n)) hover
  exact ⟨φ, d, hφ, hd, hle, hdisj, herr⟩

/-- Let `X` be a real Banach lattice with order-continuous norm. If every
pairwise disjoint sequence of nonnegative elements of `X` that converges
weakly to zero also converges to zero in norm, then `X` has the positive
Schur property. -/
private lemma hasPositiveSchurProperty_of_disjoint_weak_tendsto
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] [IsOrderContinuousNorm X]
    (h : ∀ {y : ℕ → X}, (∀ n, 0 ≤ y n) →
      Pairwise (fun n m ↦ IsVLDisjoint (y n) (y m)) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (y n)) atTop (𝓝 0) →
      Tendsto y atTop (𝓝 0)) : HasPositiveSchurProperty X := by
  intro x hx hw
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ, d, hφ, hd, -, hdisj, herr⟩ :=
    exists_disjoint_approximation_of_nonneg_weak_tendsto
      (fun n ↦ hx (ns n)) (hw.comp hns)
  have he : Tendsto (fun n ↦ toWeakSpace ℝ X (x (ns (φ n)) - d n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, toWeakSpaceCLM_eq_toWeakSpace, map_zero] using
      ((toWeakSpaceCLM ℝ X).continuous.tendsto 0).comp herr
  have hdw : Tendsto (fun n ↦ toWeakSpace ℝ X (d n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_sub, sub_sub_cancel, sub_zero] using
      (((hw.comp hns).comp hφ.tendsto_atTop).sub he)
  refine ⟨φ, ?_⟩
  simpa only [sub_add_cancel, add_zero] using herr.add (h hd hdisj hdw)

/-- Let `X` be a real Banach lattice. Suppose that for every subset `A` of `X`,
relative weak compactness of `A` is equivalent to almost order boundedness
of `A`. Then `X` has the positive Schur property. -/
private lemma hasPositiveSchurProperty_of_compactness_characterization
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] (h : ∀ A : Set X,
      IsCompact (closure (toWeakSpace ℝ X '' A)) ↔ AlmostOrderBounded A) :
    HasPositiveSchurProperty X := by
  let : IsOrderContinuousNorm X := isOrderContinuousNorm_of_almostOrderBounded fun A ↦ (h A).mpr
  apply hasPositiveSchurProperty_of_disjoint_weak_tendsto
  exact fun hx hd hw ↦ tendsto_zero_of_disjoint_weak_tendsto_of_compactness_characterization
    h hx hd hw

section KbSpace

open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap (ofFinsuppLinear)

/- `e₀` denotes the sequence of canonical unit vectors in `C₀(ℕ, ℝ)`.
For each `n`, `Finsupp.single n (1 : ℝ)` is the function that takes the
value `1` at `n` and `0` at every other index. The map `ofFinsuppLinear`
views this finitely supported function as an element of `C₀(ℕ, ℝ)`. -/
local notation "e₀" => fun n : ℕ ↦ ofFinsuppLinear (Finsupp.single n (1 : ℝ))

/-- For every finite set `s` of natural numbers, the sum of the canonical unit
vectors of `c₀` indexed by `s` has supremum norm at most `1`. -/
private lemma norm_sum_c0_units_le (s : Finset ℕ) :
    ‖∑ n ∈ s, (e₀) n‖ ≤ 1 := by
  change ‖∑ n ∈ s, ofFinsuppLinear (Finsupp.single n (1 : ℝ))‖ ≤ 1
  rw [← map_sum]
  apply (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  change ‖(∑ n ∈ s, Finsupp.single n (1 : ℝ)) i‖ ≤ 1
  by_cases hi : i ∈ s <;> simp [Finset.sum_apply, Finsupp.single_apply, hi]

/-- The sequence `(e₀ n)` of canonical unit vectors in real `c₀` converges
weakly to zero. -/
private lemma weak_tendsto_c0_units :
    Tendsto (fun n ↦ toWeakSpace ℝ C₀(ℕ, ℝ) ((e₀) n)) atTop (𝓝 0) := by
  have hp (f : StrongDual ℝ C₀(ℕ, ℝ)) (hf : 0 ≤ f) :
      Tendsto (fun n ↦ f ((e₀) n)) atTop (𝓝 0) := by
    apply Summable.tendsto_atTop_zero
    apply summable_of_sum_le (c := ‖f‖)
    · intro n
      apply StrongDual.apply_nonneg_of_nonneg hf
      intro i
      change 0 ≤ Finsupp.single n (1 : ℝ) i
      rw [Finsupp.single_apply]
      exact ite_nonneg zero_le_one le_rfl
    · intro s
      rw [← map_sum]
      exact (le_abs_self _).trans ((f.le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_sum_c0_units_le s)))
  have hb : Function.Injective ((topDualPairing ℝ C₀(ℕ, ℝ)).flip) :=
    separatingDual_iff_injective.mp inferInstance
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ hb).2
  intro f
  change Tendsto (fun n ↦ f ((e₀) n)) atTop (𝓝 (f 0))
  simpa only [← sub_apply, posPart_sub_negPart, sub_zero, map_zero] using
    (hp f⁺ (posPart_nonneg f)).sub (hp f⁻ (negPart_nonneg f))

/-- The canonical unit vectors `(e₀ n)` of real `c₀` fail to converge to zero
in the supremum norm. -/
private lemma not_tendsto_c0_units : ¬ Tendsto (e₀) atTop (𝓝 0) := by
  intro h
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp h 1 zero_lt_one).exists
  rw [dist_zero_right] at hn
  have hle := ((e₀) n).toBCF.norm_coe_le_norm n
  change ‖Finsupp.single n (1 : ℝ) n‖ ≤ ‖(e₀) n‖ at hle
  simpa only [Finsupp.single_eq_same, norm_one, lt_self_iff_false] using hle.trans_lt hn

/-- Every real Banach lattice with the positive Schur property is a KB-space. -/
private lemma isKbSpace_of_hasPositiveSchurProperty
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] (h : HasPositiveSchurProperty X) : IsKbSpace X := by
  apply BanachLattice.isKbSpace_of_not_containsLatticeCopy_c0
  rintro ⟨Z, hZ, ⟨e⟩⟩
  let : BanachLattice Z := Z.banachLatticeCoe hZ
  let T : C₀(ℕ, ℝ) →L[ℝ] X :=
    Z.toSubmodule.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hp (n : ℕ) : 0 ≤ T ((e₀) n) := by
    apply e.toVecLatHom.map_nonneg
    intro i
    change 0 ≤ Finsupp.single n (1 : ℝ) i
    rw [Finsupp.single_apply]
    exact ite_nonneg zero_le_one le_rfl
  have hw := ((WeakSpace.map T).continuous.tendsto 0).comp weak_tendsto_c0_units
  rw [map_zero] at hw
  have ht := h (fun n ↦ T ((e₀) n)) hp hw
  have hz : Tendsto (fun n ↦ e.toContinuousLinearEquiv ((e₀) n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds] at ht ⊢
    exact ht
  apply not_tendsto_c0_units
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply, map_zero] using
    (e.toContinuousLinearEquiv.symm.continuous.tendsto 0).comp hz

end KbSpace

/-- Let `X` be a real Banach lattice with order-continuous norm. Every almost
order bounded subset of `X` is relatively weakly compact. -/
private lemma isCompact_closure_of_almostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [BanachLattice X] [IsOrderContinuousNorm X] {A : Set X} (hA : AlmostOrderBounded A) :
    IsCompact (closure (toWeakSpace ℝ X '' A)) := by
  have ha := almostOrderBounded_iff_subset_add_closedBall.mp hA
  apply NormedSpace.isCompact_closure_of_isBounded ℝ X
  · rw [Set.preimage_image_eq _ (toWeakSpace ℝ X).injective]
    obtain ⟨u, -, hu⟩ := ha 1 zero_lt_one
    have hb : Bornology.IsBounded (Set.Icc (-u) u) :=
      NormedVectorLattice.isBounded_of_bddBelow_bddAbove bddBelow_Icc bddAbove_Icc
    exact (hb.add Metric.isBounded_closedBall).subset hu
  · apply NormedSpace.closure_subset_range_of_weak_approximation
    intro ε hε
    obtain ⟨u, -, hu⟩ := ha ε hε
    refine ⟨Set.Icc (-u) u, BanachLattice.isCompact_toWeakSpace_Icc X (-u) u, ?_⟩
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hu hx
    exact ⟨y, hy, by rw [add_sub_cancel_left]; exact mem_closedBall_zero_iff.mp hz⟩

open Set BidualSpace

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [BanachLattice X]

/-- For every nonnegative `x : X`, the canonical image of `x` in the bidual,
viewed as the functional `f ↦ f x` on the dual of `X`, is order continuous. -/
private lemma orderContinuous_inclusion_of_nonneg {x : X} (hx : 0 ≤ x) :
    IsOrderContinuousOp (StrongDual.toOrderDualSpace (BidualSpace.inclusion x)).toLinearMap := by
  apply ((OrderContinuousOp.characterization _).out 2 1).mp
  intro ι _ _ _ f hf hp hglb
  have hn : IsLUB (range (fun i ↦ -f i)) 0 := by
    simpa only [← Set.image_neg_eq_neg, ← Set.range_comp, Function.comp_def, neg_zero]
      using hglb.neg
  have hm : Monotone (fun i ↦ -f i) := fun _ _ h ↦ neg_le_neg (hf h)
  have he := BidualSpace.isLUB_apply_of_directedOn _ (range_nonempty _)
    hm.directed_le.directedOn_range 0 hn x hx
  change IsGLB (range fun i ↦ |f i x|) 0
  refine ⟨by rintro _ ⟨i, rfl⟩; exact abs_nonneg _, ?_⟩
  intro b hb
  apply neg_le_neg_iff.mp
  rw [neg_zero]
  apply he.2
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  change -(f i x) ≤ -b
  exact neg_le_neg ((hb (mem_range_self i)).trans_eq
    (abs_of_nonneg (StrongDual.apply_nonneg_of_nonneg (hp i) hx)))

/-- Let `F` be a nonnegative element of the bidual of `X` that is order
continuous as a functional on the dual of `X`. If `F` is lattice-disjoint
from the canonical image of every `x : X`, then every element of the
carrier of `F` is zero. -/
private lemma eq_zero_of_mem_carrier_of_disjoint_inclusion
    {F : BidualSpace X} (hF : 0 ≤ F)
    (hoc : IsOrderContinuousOp (StrongDual.toOrderDualSpace F).toLinearMap)
    (hd : ∀ x : X, IsVLDisjoint F (BidualSpace.inclusion x))
    {φ : StrongDual ℝ X} (hφ : φ ∈ OrderBoundedHom.carrier (StrongDual.toOrderDualSpace F)) :
    φ = 0 := by
  apply (abs_eq_zero_iff_zero φ).mp
  refine le_antisymm (StrongDual.le_iff.mpr fun x hx ↦ ?_) (abs_nonneg _)
  let J := BidualSpace.inclusion (X := X)
  let e : BidualSpace X ≃o OrderDualSpace (StrongDual ℝ X) :=
    { StrongDual.equivOrderDualSpace.toEquiv with map_rel_iff' := Iff.rfl }
  have hj : 0 ≤ J x := BidualSpace.inclusion_nonneg hx
  have hd' : IsVLDisjoint (StrongDual.toOrderDualSpace F) (StrongDual.toOrderDualSpace (J x)) :=
    isVLDisjoint_of_inf_eq_zero ((e.map_inf F (J x)).symm.trans
      ((congrArg e (inf_eq_zero_of_isVLDisjoint hF hj (hd x))).trans rfl))
  have hsub := ((OrderBoundedHom.nakano_theorem _ _ hoc
    (orderContinuous_inclusion_of_nonneg hx)).out 1 2).mp hd'
  have hn : φ ∈ OrderBoundedHom.null (StrongDual.toOrderDualSpace (BidualSpace.inclusion x)) :=
    hsub hφ
  rw [OrderBoundedHom.mem_null, abs_of_nonneg
    (show 0 ≤ StrongDual.toOrderDualSpace (BidualSpace.inclusion x) from hj)] at hn
  exact hn.le

/-- Let `F` be a nonnegative element of the bidual of `X` that is order
continuous as a functional on the dual of `X`. If `F` is lattice-disjoint
from the canonical image of every `x : X`, then `F = 0`. -/
private lemma eq_zero_of_disjoint_inclusion {F : BidualSpace X} (hF : 0 ≤ F)
    (hoc : IsOrderContinuousOp (StrongDual.toOrderDualSpace F).toLinearMap)
    (hd : ∀ x : X, IsVLDisjoint F (BidualSpace.inclusion x)) : F = 0 := by
  obtain ⟨B, hB⟩ := OrderBoundedHom.exists_band_coe_eq_null_of_orderContinuous
    (StrongDual.toOrderDualSpace F) hoc
  refine le_antisymm (StrongDual.le_iff.mpr fun φ hφ ↦ ?_) hF
  have hn : φ ∈ OrderBoundedHom.null (StrongDual.toOrderDualSpace F) := by
    change φ ∈ (OrderBoundedHom.null (StrongDual.toOrderDualSpace F) : Set (StrongDual ℝ X))
    rw [← hB, ← Band.eq_disjointComplement_disjointComplement B]
    intro ψ hψ
    rw [hB] at hψ
    rw [eq_zero_of_mem_carrier_of_disjoint_inclusion hF hoc hd (φ := ψ) hψ]
    exact isVLDisjoint_zero_right _
  rw [OrderBoundedHom.mem_null, abs_of_nonneg (show 0 ≤ StrongDual.toOrderDualSpace F from hF),
    abs_of_nonneg hφ] at hn
  exact hn.le

/-- Let `X` be a real KB-space and let `F` be a nonnegative element of its
bidual. If `F` is order continuous as a functional on the dual of `X`,
then `F` belongs to the canonical image of `X` in its bidual. -/
private lemma mem_range_inclusion_of_nonneg_orderContinuous [IsKbSpace X]
    {F : BidualSpace X} (hF : 0 ≤ F)
    (hoc : IsOrderContinuousOp (StrongDual.toOrderDualSpace F).toLinearMap) :
    F ∈ range (BidualSpace.inclusion (X := X)) := by
  obtain ⟨B, hB⟩ := IsKbSpace.exists_band_range_inclusion (X := X)
  obtain ⟨P, hP⟩ := HasProjectionProperty.exists_projectionBand B
  have hr := hB.trans hP.symm
  let G := F - P.bandProjection F
  have hg : 0 ≤ G := sub_nonneg.mpr (Positive.le_iff.mp P.bandProjection_le_id F hF)
  have hle : G ≤ F := sub_le_self _ (Positive.zero_le_iff.mp P.bandProjection_nonneg F hF)
  obtain ⟨D, hD⟩ := OrderContinuousOp.ogasawara_theorem (X := StrongDual ℝ X) (Y := ℝ)
  have hfmem : StrongDual.toOrderDualSpace F ∈ (D : Set (OrderBoundedHom (StrongDual ℝ X) ℝ)) := by
    rw [hD, OrderContinuousOp.mem_OrderContinuousOperator]
    exact hoc
  have hgmem : StrongDual.toOrderDualSpace G ∈ (D : Set (OrderBoundedHom (StrongDual ℝ X) ℝ)) :=
    D.toBand.toOrderIdeal.solid hfmem (show 0 ≤ StrongDual.toOrderDualSpace G from hg) hle
  rw [hD, OrderContinuousOp.mem_OrderContinuousOperator] at hgmem
  have hz : F = P.bandProjection F := sub_eq_zero.mp (eq_zero_of_disjoint_inclusion hg hgmem
    fun x ↦ P.id_sub_bandProjection_mem F (BidualSpace.inclusion x) (hr ▸ mem_range_self x))
  rw [hr]
  exact hz ▸ P.bandProjection_mem F

/-- Let `X` be a real KB-space. Every element `F` of its bidual that is order
continuous as a functional on the dual of `X` belongs to the canonical
image of `X` in its bidual. -/
private lemma mem_range_inclusion_of_orderContinuous [IsKbSpace X] {F : BidualSpace X}
    (hoc : IsOrderContinuousOp (StrongDual.toOrderDualSpace F).toLinearMap) :
    F ∈ range (BidualSpace.inclusion (X := X)) := by
  obtain ⟨B, hB⟩ := IsKbSpace.exists_band_range_inclusion (X := X)
  rw [hB]
  apply B.mem_of_abs_mem
  change |F| ∈ (B : Set (BidualSpace X))
  rw [← hB]
  apply mem_range_inclusion_of_nonneg_orderContinuous (abs_nonneg F)
  have he : StrongDual.toOrderDualSpace |F| = |StrongDual.toOrderDualSpace F| := by
    ext φ
    rfl
  rw [he]
  apply ((OrderContinuousOp.characterization (StrongDual.toOrderDualSpace F)).out 1 4).mp
  exact hoc

open scoped lp

/-- Let `A` be a relatively weakly compact subset of `X` and let `(xₙ)` be a
sequence in `A`. Suppose that `(φₙ)` is a sequence of continuous linear
functionals on `X` and that some `C ≥ 0` satisfies
`∑ n ∈ s, ‖φₙ(y)‖ ≤ C * ‖y‖` for every `y : X` and every finite set `s`
of natural numbers. Then for every `ε > 0`, there is an index `n` with
`‖φₙ(xₙ)‖ < ε`. -/
private lemma not_large_diagonal_of_isCompact {A : Set X}
    (hA : IsCompact (closure (toWeakSpace ℝ X '' A)))
    {x : ℕ → X} (hx : ∀ n, x n ∈ A) (φ : ℕ → StrongDual ℝ X)
    {C : ℝ} (hC : 0 ≤ C) (hs : ∀ y : X, ∀ s : Finset ℕ, ∑ n ∈ s, ‖φ n y‖ ≤ C * ‖y‖)
    {ε : ℝ} (hε : 0 < ε) (hl : ∀ n, ε ≤ ‖φ n (x n)‖) : False := by
  let T := lp.l1MapOfSumBound φ hC hs
  obtain ⟨a, _, k, hk, hlim⟩ := (WeakSpace.isCompact_iff_isSeqCompact.mp hA)
    (fun n ↦ subset_closure (mem_image_of_mem _ (hx n)))
  have hweak := (WeakSpace.map T).continuous.tendsto a |>.comp hlim
  have hnorm : Tendsto (fun n ↦ T (x (k n))) atTop
      (𝓝 (T ((toWeakSpace ℝ X).symm a))) := lp.tendsto_l1_of_weak_tendsto hweak
  have hdiag := lp.tendsto_diagonal_norm_zero hnorm hk
  exact hε.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hdiag (fun n ↦ hl (k n)))

/-- Let `(gₙ)` be a sequence of nonnegative continuous linear functionals on
`X`, and let `(φₙ)` be a sequence of continuous linear functionals on `X`
such that `|φₙ| ≤ gₙ - gₙ₊₁` for every `n`. Then for every `y : X` and every
finite set `s` of natural numbers, `∑ n ∈ s, ‖φₙ(y)‖ ≤ ‖g₀‖ * ‖y‖`. -/
private lemma sum_norm_le_of_le_dual_differences {g φ : ℕ → StrongDual ℝ X}
    (hp : ∀ n, 0 ≤ g n) (hd : ∀ n, |φ n| ≤ g n - g (n + 1))
    (y : X) (s : Finset ℕ) : ∑ n ∈ s, ‖φ n y‖ ≤ ‖g 0‖ * ‖y‖ := by
  let m := s.sup id + 1
  have hs : s ⊆ Finset.range m := fun n hn ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  calc
    _ ≤ ∑ n ∈ Finset.range m, ‖φ n y‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ norm_nonneg _)
    _ ≤ ∑ n ∈ Finset.range m, (g n |y| - g (n + 1) |y|) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact ((OrderBoundedHom.isLUB_abs_apply (f := StrongDual.toOrderDualSpace (φ n))
        (abs_nonneg y)).1 ⟨y, le_rfl, rfl⟩).trans (StrongDual.le_iff.mp (hd n) _ (abs_nonneg y))
    _ = g 0 |y| - g m |y| := Finset.sum_range_sub' (fun n ↦ g n |y|) m
    _ ≤ g 0 |y| := sub_le_self _ (StrongDual.apply_nonneg_of_nonneg (hp m) (abs_nonneg y))
    _ ≤ _ := by
      have h := (g 0).le_opNorm |y|
      rw [Real.norm_eq_abs, norm_abs_eq_norm] at h
      exact (le_abs_self _).trans h

universe u

/-- Let `(fᵢ)` be a decreasing net of nonnegative continuous linear functionals
on a real Banach lattice `E`, with infimum zero in the dual. Suppose that
`fᵢ(|x|) ≥ ε` for some index `i`, some `x : E`, and some `ε > 0`. Then there
exist an index `j` and a continuous linear functional `φ` on `E` such that
`|φ| ≤ fᵢ - fⱼ` and `‖φ(x)‖ ≥ ε / 2`. -/
private lemma exists_large_dual_difference
    {E : Type u} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [BanachLattice E]
    {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {f : ι → StrongDual ℝ E} (hf : Antitone f) (hp : ∀ i, 0 ≤ f i)
    (hglb : IsGLB (range f) 0) {ε : ℝ} (hε : 0 < ε)
    (i : ι) (x : E) (hx : ε ≤ f i |x|) :
    ∃ j : ι, ∃ φ : StrongDual ℝ E, |φ| ≤ f i - f j ∧ ε / 2 ≤ ‖φ x‖ := by
  have hg : IsGLB (range fun j ↦ |f j (|x|)|) 0 := by
    have he := (OrderContinuousOp.characterization
      (StrongDual.toOrderDualSpace (BidualSpace.inclusion |x|))).out 1 2
    exact he.mp (orderContinuous_inclusion_of_nonneg (abs_nonneg x)) hf hp hglb
  obtain ⟨j, hj⟩ : ∃ j, f j |x| < ε / 2 := by
    by_contra! h
    exact (half_pos hε).not_ge (hg.2 (by
      rintro _ ⟨j, rfl⟩
      exact (h j).trans (le_abs_self _)))
  obtain ⟨k, hi, hk⟩ := exists_ge_ge i j
  have hle := StrongDual.le_iff.mp (hf hk) |x| (abs_nonneg x)
  refine ⟨k, ?_⟩
  by_contra! h
  have hb : (f i - f k) |x| ≤ ε / 2 := by
    change BidualSpace.inclusion |x| (f i - f k) ≤ _
    rw [BidualSpace.inclusion_abs]
    apply (OrderBoundedHom.isLUB_abs_apply
      (f := StrongDual.toOrderDualSpace (BidualSpace.inclusion x)) (sub_nonneg.mpr (hf hi))).2
    rintro _ ⟨φ, hφ, rfl⟩
    exact (h φ hφ).le
  change f i |x| - f k |x| ≤ ε / 2 at hb
  linarith

/-- Let `A` be a relatively weakly compact subset of a real Banach lattice `E`,
and let `(fᵢ)` be a decreasing net of nonnegative continuous linear functionals
on `E` with infimum zero in the dual. For every `ε > 0`, there exists an index
`i` such that `fᵢ(|x|) < ε` for every `x ∈ A`. -/
private lemma exists_uniform_bound_on_abs_of_isCompact
    {E : Type u} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [BanachLattice E]
    {A : Set E} (hA : IsCompact (closure (toWeakSpace ℝ E '' A)))
    {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    {f : ι → StrongDual ℝ E} (hf : Antitone f) (hp : ∀ i, 0 ≤ f i)
    (hglb : IsGLB (range f) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, ∀ x ∈ A, f i |x| < ε := by
  by_contra! h
  choose x hx hl using h
  choose j φ hd hb using fun i ↦ exists_large_dual_difference hf hp hglb hε i (x i) (hl i)
  let k : ℕ → ι := Nat.rec (Classical.arbitrary ι) (fun _ i ↦ j i)
  have hs := sum_norm_le_of_le_dual_differences (g := fun n ↦ f (k n))
    (φ := fun n ↦ φ (k n)) (fun n ↦ hp (k n)) (fun n ↦ hd (k n))
  exact not_large_diagonal_of_isCompact hA (fun n ↦ hx (k n)) (fun n ↦ φ (k n))
    (norm_nonneg _) hs (half_pos hε) (fun n ↦ hb (k n))

/-- Let `A` be a relatively weakly compact subset of a real Banach lattice
`X`. Every element of the weak-star closure of the canonical image of the
solid hull of `A` in the bidual of `X` is order continuous as a functional
on the dual of `X`. -/
private lemma orderContinuous_of_mem_closure_solidHull {A : Set X}
    (hA : IsCompact (closure (toWeakSpace ℝ X '' A)))
    {F : WeakDual ℝ (StrongDual ℝ X)}
    (hF : F ∈ closure (NormedSpace.inclusionInDoubleDualWeak ℝ X ''
      (toWeakSpace ℝ X '' {y : X | ∃ x ∈ A, |y| ≤ |x|}))) :
    IsOrderContinuousOp (StrongDual.toOrderDualSpace (WeakDual.toStrongDual F)).toLinearMap := by
  apply ((OrderContinuousOp.characterization _).out 2 1).mp
  intro ι _ _ _ f hf hp hglb
  change IsGLB (range fun i ↦ |F (f i)|) 0
  refine ⟨by rintro _ ⟨i, rfl⟩; exact abs_nonneg _, ?_⟩
  intro b hb
  by_contra! h
  obtain ⟨i, hi⟩ := exists_uniform_bound_on_abs_of_isCompact hA hf hp hglb (half_pos h)
  have hc : IsClosed {G : WeakDual ℝ (StrongDual ℝ X) | |G (f i)| ≤ b / 2} :=
    isClosed_le (WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ X)) (f i)).abs
      continuous_const
  apply (half_lt_self h).not_ge
  refine (hb (mem_range_self i)).trans (closure_minimal ?_ hc hF)
  rintro _ ⟨_, ⟨y, ⟨x, hx, hy⟩, rfl⟩, rfl⟩
  exact (StrongDual.abs_apply_le_apply_abs (hp i) y).trans
    ((StrongDual.apply_le_apply_of_nonneg (hp i) hy).trans (hi x hx).le)

/-- Every relatively weakly compact subset of `X` is norm bounded. -/
private lemma isBounded_of_isCompact_weak_closure {A : Set X}
    (hA : IsCompact (closure (toWeakSpace ℝ X '' A))) : Bornology.IsBounded A := by
  have hb := WeakSpace.isBounded_preimage_of_isSeqCompact
    (WeakSpace.isCompact_iff_isSeqCompact.mp hA)
  exact hb.subset fun x hx ↦ show toWeakSpace ℝ X x ∈ closure (toWeakSpace ℝ X '' A) from
    subset_closure (mem_image_of_mem _ hx)

/-- In a real KB-space `X`, the solid hull `{y | ∃ x ∈ A, |y| ≤ |x|}` of a
relatively weakly compact set `A` is relatively weakly compact. -/
private lemma isCompact_closure_solidHull [IsKbSpace X] {A : Set X}
    (hA : IsCompact (closure (toWeakSpace ℝ X '' A))) :
    IsCompact (closure (toWeakSpace ℝ X '' {y : X | ∃ x ∈ A, |y| ≤ |x|})) := by
  apply NormedSpace.isCompact_closure_of_isBounded ℝ X
  · rw [preimage_image_eq _ (toWeakSpace ℝ X).injective]
    obtain ⟨C, hC⟩ := (isBounded_of_isCompact_weak_closure hA).exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro y ⟨x, hx, hy⟩
    exact (norm_le_norm_of_abs_le_abs hy).trans (hC x hx)
  · intro F hF
    obtain ⟨x, hx⟩ := mem_range_inclusion_of_orderContinuous
      (F := WeakDual.toStrongDual F) (orderContinuous_of_mem_closure_solidHull hA hF)
    exact ⟨toWeakSpace ℝ X x, congrArg StrongDual.toWeakDual hx⟩

/-- Let `(xₙ)` be a sequence in `X` that converges weakly to `a`. If `xₙ` is
lattice-disjoint from a fixed element `b : X` for all sufficiently large `n`,
then `a` is lattice-disjoint from `b`. -/
private lemma disjoint_of_weak_tendsto {x : ℕ → X} {a b : X}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X a)))
    (hd : ∀ᶠ n in atTop, IsVLDisjoint (x n) b) : IsVLDisjoint a b := by
  let S := ({b} : Set X)ᵈ
  have hv : Convex ℝ S := (Band.disjointComplement {b}).toOrderIdeal.toSubmodule.convex
  have hc : IsClosed (toWeakSpace ℝ X '' S) := by
    rw [← closure_eq_iff_isClosed, ← hv.toWeakSpace_closure ℝ,
      (show IsClosed S from isClosed_disjointComplement {b}).closure_eq]
  have ha : a ∈ S := by
    apply (toWeakSpace ℝ X).injective.mem_set_image.mp
    apply hc.mem_of_tendsto hw
    filter_upwards [hd] with n hn
    exact mem_image_of_mem _ (show x n ∈ S by simpa [S, disjointComplement] using hn)
  exact ha b rfl

/-- If a pairwise lattice-disjoint sequence in `X` converges weakly, then
its weak limit is zero. -/
private lemma weak_limit_eq_zero_of_disjoint {x : ℕ → X} {a : WeakSpace ℝ X}
    (hd : Pairwise (fun n m ↦ IsVLDisjoint (x n) (x m)))
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 a)) : a = 0 := by
  let b := (toWeakSpace ℝ X).symm a
  have ht : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X b)) := hw
  have hb : IsVLDisjoint b b := by
    apply disjoint_of_weak_tendsto ht
    filter_upwards with n
    apply isVLDisjoint_comm.mp
    apply disjoint_of_weak_tendsto ht
    filter_upwards [eventually_gt_atTop n] with m hm using hd hm.ne'
  have hz : b = 0 := (abs_eq_zero_iff_zero b).mp (by
    simpa only [IsVLDisjoint, inf_idem] using hb)
  exact congrArg (toWeakSpace ℝ X) hz

/-- Let `X` be a real Banach lattice with the positive Schur property, and let
`A` be a relatively weakly compact subset of `X`. Every pairwise lattice-disjoint
sequence of nonnegative elements of `A` converges to zero in norm. -/
private lemma tendsto_zero_of_disjoint_of_isCompact (h : HasPositiveSchurProperty X)
    {A : Set X} (hA : IsCompact (closure (toWeakSpace ℝ X '' A)))
    {x : ℕ → X} (hx : ∀ n, 0 ≤ x n) (hm : ∀ n, x n ∈ A)
    (hd : Pairwise (fun n m ↦ IsVLDisjoint (x n) (x m))) : Tendsto x atTop (𝓝 0) := by
  by_contra hn
  obtain ⟨s, hs, hf⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨a, -, k, hk, hw⟩ := (WeakSpace.isCompact_iff_isSeqCompact.mp hA)
    (fun n ↦ subset_closure (mem_image_of_mem _ (hm (φ n))))
  have hd' : Pairwise (fun n m ↦ IsVLDisjoint (x (φ (k n))) (x (φ (k m)))) :=
    fun _ _ hnm ↦ hd ((hφ.comp hk).injective.ne hnm)
  rw [weak_limit_eq_zero_of_disjoint hd' hw] at hw
  have ht := h (fun n ↦ x (φ (k n))) (fun n ↦ hx _) hw
  obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, x (φ (k n)) ∈ s from ht hs).exists
  exact hbad (k n) hn

/-- Let `A` be a norm-bounded subset of `X`. Suppose that for every `u ≥ 0`
there is an `x ∈ A` with `‖(|x| - u)⁺‖ > ε`. Then for every `e ≥ 0` and
`δ > 0`, there exist `x ∈ A` and `y : X` such that `0 ≤ y ≤ |x|`,
`‖y‖ > ε`, and `‖y ⊓ e‖ ≤ δ`. -/
private lemma exists_large_remainder_with_small_overlap {A : Set X}
    (hb : Bornology.IsBounded A) {ε : ℝ}
    (hbad : ∀ u : X, 0 ≤ u → ∃ x ∈ A, ε < ‖(|x| - u)⁺‖)
    {e : X} (he : 0 ≤ e) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : X, 0 ≤ y ∧ (∃ x ∈ A, y ≤ |x|) ∧ ε < ‖y‖ ∧ ‖y ⊓ e‖ ≤ δ := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨K, hK⟩ := exists_gt (max (0 : ℝ) (C / δ))
  have hk := (le_max_left _ _).trans_lt hK
  obtain ⟨x, hx, hn⟩ := hbad (K • e) (smul_nonneg hk.le he)
  refine ⟨(|x| - K • e)⁺, posPart_nonneg _, ⟨x, hx, sup_le (sub_le_self _ (smul_nonneg hk.le he))
    (abs_nonneg x)⟩, hn, ?_⟩
  have ht := BanachLattice.posPart_sub_smul_inf_le |x| e (abs_nonneg x) he K hk
  have hnorm : ‖(|x| - K • e)⁺ ⊓ e‖ ≤ ‖K⁻¹ • |x|‖ := by
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg (le_inf (posPart_nonneg _) he),
      abs_of_nonneg (smul_nonneg (inv_nonneg.mpr hk.le) (abs_nonneg x))]
    exact ht
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le), norm_abs_eq_norm] at hnorm
  exact hnorm.trans ((inv_mul_le_iff₀ hk).mpr ((hC x hx).trans
    ((div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hK)).le))

/-- Let `A` be a norm-bounded subset of `X`. Suppose that for every `u ≥ 0`
there is an `x ∈ A` with `‖(|x| - u)⁺‖ > ε`. Given a finite set `s` of pairs
`(i, z)` with `i : ℕ` and `z` a nonnegative vector in `X`, there exist an
index `j`, a vector `y : X`, and an `x ∈ A` such that `0 ≤ y ≤ |x|`
and `‖y‖ > ε`. For every `(i, z) ∈ s`, we have `i < j` and
`‖z ⊓ y‖ ≤ (1 / 2) ^ i * (1 / 2) ^ j`. -/
private lemma exists_next_remainder {A : Set X} (hb : Bornology.IsBounded A) {ε : ℝ}
    (hbad : ∀ u : X, 0 ≤ u → ∃ x ∈ A, ε < ‖(|x| - u)⁺‖)
    (s : Finset (ℕ × X)) (hs : ∀ z ∈ s, 0 ≤ z.2) :
    ∃ y : ℕ × X, (0 ≤ y.2 ∧ (∃ x ∈ A, y.2 ≤ |x|) ∧ ε < ‖y.2‖) ∧
      ∀ z ∈ s, z.1 < y.1 ∧ ‖z.2 ⊓ y.2‖ ≤ (1 / 2 : ℝ) ^ z.1 * (1 / 2 : ℝ) ^ y.1 := by
  classical
  let k := s.sup Prod.fst + 1
  let e := ∑ z ∈ s, z.2
  have he : 0 ≤ e := Finset.sum_nonneg hs
  obtain ⟨y, hy, hx, hn, ho⟩ := exists_large_remainder_with_small_overlap hb hbad he
    (δ := (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) (by positivity)
  refine ⟨(k, y), ⟨hy, hx, hn⟩, fun z hz ↦ ?_⟩
  have hk : z.1 < k := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hz)
  have hz' : z.2 ≤ e := Finset.single_le_sum hs hz
  refine ⟨hk, le_trans ?_ (ho.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk.le) (by positivity)))⟩
  apply norm_le_norm_of_abs_le_abs
  change |z.2 ⊓ y| ≤ |y ⊓ e|
  rw [abs_of_nonneg (le_inf (hs z hz) hy), abs_of_nonneg (le_inf hy he), inf_comm]
  exact inf_le_inf_left _ hz'

/-- Let `A` be a norm-bounded subset of `X`. Suppose that for every `u ≥ 0`
there is an `x ∈ A` with `‖(|x| - u)⁺‖ > ε`. Then there exists a sequence
`(yₙ)` of nonnegative elements of `X` such that for each `n`, `‖yₙ‖ > ε`
and `yₙ ≤ |x|` for some `x ∈ A`. Moreover,
`‖yₙ ⊓ yₘ‖ ≤ (1 / 2) ^ n * (1 / 2) ^ m` whenever `n ≠ m`. -/
private lemma exists_large_remainders {A : Set X} (hb : Bornology.IsBounded A) {ε : ℝ}
    (hbad : ∀ u : X, 0 ≤ u → ∃ x ∈ A, ε < ‖(|x| - u)⁺‖) :
    ∃ y : ℕ → X, (∀ n, 0 ≤ y n) ∧ (∀ n, ∃ x ∈ A, y n ≤ |x|) ∧ (∀ n, ε < ‖y n‖) ∧
      ∀ n m, n ≠ m → ‖y n ⊓ y m‖ ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ m := by
  obtain ⟨f, hf, hr⟩ := exists_seq_of_forall_finset_exists
    (fun z : ℕ × X ↦ 0 ≤ z.2 ∧ (∃ x ∈ A, z.2 ≤ |x|) ∧ ε < ‖z.2‖)
    (fun z y ↦ z.1 < y.1 ∧ ‖z.2 ⊓ y.2‖ ≤ (1 / 2 : ℝ) ^ z.1 * (1 / 2 : ℝ) ^ y.1)
    (fun s hs ↦ exists_next_remainder hb hbad s (fun z hz ↦ (hs z hz).1))
  have hm : StrictMono fun n ↦ (f n).1 := fun _ _ h ↦ (hr _ _ h).1
  have hp (n : ℕ) : (1 / 2 : ℝ) ^ (f n).1 ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm.id_le n)
  have hle (n m : ℕ) (h : n < m) :
      ‖(f n).2 ⊓ (f m).2‖ ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ m :=
    (hr n m h).2.trans (mul_le_mul (hp n) (hp m) (by positivity) (by positivity))
  refine ⟨fun n ↦ (f n).2, fun n ↦ (hf n).1, fun n ↦ (hf n).2.1,
    fun n ↦ (hf n).2.2, fun n m h ↦ ?_⟩
  rcases lt_or_gt_of_ne h with h | h
  · exact hle n m h
  · simpa only [inf_comm, mul_comm] using hle m n h

/-- Let `A` be a norm-bounded subset of `X`. Suppose that every pairwise
lattice-disjoint sequence of nonnegative elements of the solid hull of `A`
converges to zero in norm. Then `A` is almost order bounded. -/
private lemma almostOrderBounded_of_disjoint_tendsto {A : Set X} (hb : Bornology.IsBounded A)
    (h : ∀ {d : ℕ → X}, (∀ n, 0 ≤ d n) → (∀ n, ∃ x ∈ A, |d n| ≤ |x|) →
      Pairwise (fun n m ↦ IsVLDisjoint (d n) (d m)) → Tendsto d atTop (𝓝 0)) :
    AlmostOrderBounded A := by
  intro ε hε
  by_contra! hbad
  obtain ⟨y, hy, hx, hn, ho⟩ := exists_large_remainders hb hbad
  obtain ⟨d, hd, hle, hdisj, herr⟩ := exists_disjoint_approximation_of_small_overlap hy ho
  have hm (n : ℕ) : ∃ x ∈ A, |d n| ≤ |x| := by
    obtain ⟨x, hA, hxy⟩ := hx n
    exact ⟨x, hA, by rw [abs_of_nonneg (hd n)]; exact (hle n).trans hxy⟩
  have ht : Tendsto y atTop (𝓝 0) := by
    simpa only [sub_add_cancel, add_zero] using herr.add (h hd hm hdisj)
  have ht' : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := by simpa using ht.norm
  exact hε.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds ht' (fun n ↦ (hn n).le))

/-- A real Banach lattice has the positive Schur property if and only if, for every
subset, relative weak compactness is equivalent to almost order boundedness. -/
theorem hasPositiveSchurProperty_iff_isCompact_closure_toWeakSpace_iff_almostOrderBounded :
    HasPositiveSchurProperty X ↔ ∀ A : Set X,
      IsCompact (closure (toWeakSpace ℝ X '' A)) ↔ AlmostOrderBounded A := by
  refine ⟨?_, hasPositiveSchurProperty_of_compactness_characterization⟩
  intro h A
  let : IsKbSpace X := isKbSpace_of_hasPositiveSchurProperty h
  refine ⟨fun hA ↦ ?_, isCompact_closure_of_almostOrderBounded⟩
  apply almostOrderBounded_of_disjoint_tendsto (isBounded_of_isCompact_weak_closure hA)
  intro d hd hm hdisj
  exact tendsto_zero_of_disjoint_of_isCompact h (isCompact_closure_solidHull hA) hd hm hdisj
