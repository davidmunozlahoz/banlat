/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.ALSpace.Sequences
import BanLat.AlmostOrderBounded.Bands
import BanLat.AlmostOrderBounded.Maps
import BanLat.AlmostOrderBounded.WeakClosure
import BanLat.Examples.Lp.DunfordPettisFinite
import BanLat.Substructures.Band.BandProjection.Lattice

/-!
# Dunford–Pettis equivalences for arbitrary measures

Let `μ` be a measure and let `F` be a norm-bounded subset of real `L¹(μ)`.
The theorem `MeasureTheory.Lp.dunford_pettis_general` gives six equivalent
conditions on `F`.

* `F` is relatively weakly compact.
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

open MeasureTheory
open scoped lp

/-- Let `μ` be a finite measure and let `X` be a real Banach lattice that is
lattice isometric to `L¹(μ)`. Then a norm-bounded subset `F` of `X` is
relatively weakly compact if and only if it is almost order bounded. -/
theorem BanachLatEquiv.isCompact_weakClosure_iff_almostOrderBounded_of_L1_model
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (e : BanachLatEquiv X (Lp ℝ 1 μ)) {F : Set X} (hF : Bornology.IsBounded F) :
    IsCompact (closure (toWeakSpace ℝ X '' F)) ↔ AlmostOrderBounded F := by
  have hb : Bornology.IsBounded (e '' F) :=
    e.toLinearIsometryEquiv.isometry.lipschitzWith.isBounded_image hF
  exact (e.toContinuousLinearEquiv.isCompact_weakClosure_image_iff F).symm.trans
    (((Lp.dunford_pettis_finite hb).out 1 3).trans e.almostOrderBounded_image_iff)

/-- Let `(fₙ)` be a norm-bounded sequence in a real AL-space. Its range is
relatively weakly compact if and only if it is almost order bounded. -/
theorem ALSpace.isCompact_weakClosure_range_iff_almostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [ALSpace X]
    {f : ℕ → X} (hb : Bornology.IsBounded (Set.range f)) :
    IsCompact (closure (toWeakSpace ℝ X '' Set.range f)) ↔ AlmostOrderBounded (Set.range f) := by
  obtain ⟨u, _, hf, Ω, mΩ, ν, hν, ⟨e⟩⟩ := exists_principalBand_L1_model_of_isBounded hb
  let B := Band.principal u
  let g (n : ℕ) : B.toVectorSublattice := ⟨f n, hf ⟨n, rfl⟩⟩
  have hg : Bornology.IsBounded (Set.range g) :=
    Metric.isBounded_range_iff.mpr ((Metric.isBounded_range_iff (f := f)).mp hb)
  have himage : Subtype.val '' Set.range g = Set.range f := (Set.range_comp _ g).symm
  have hband (D : Band X) : ∀ F : Set D.toVectorSublattice,
      AlmostOrderBounded (Subtype.val '' F) ↔ AlmostOrderBounded F := by
    obtain ⟨P, hP⟩ := HasProjectionProperty.exists_projectionBand D
    obtain rfl : P.toBand = D := SetLike.ext' hP
    exact fun _ ↦ P.almostOrderBounded_coe_image_iff
  rw [← himage]
  exact (B.toSubmodule.isCompact_weakClosure_subtype_image_iff B.isClosed_coe _).trans
    ((e.isCompact_weakClosure_iff_almostOrderBounded_of_L1_model hg).trans
      (hband B (Set.range g)).symm)

/-- Let `F` be a norm-bounded, almost order bounded subset of a real AL-space.
Then `F` is relatively weakly compact. -/
theorem ALSpace.isCompact_weakClosure_of_almostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [ALSpace X]
    {F : Set X} (hb : Bornology.IsBounded F) (hF : AlmostOrderBounded F) :
    IsCompact (closure (toWeakSpace ℝ X '' F)) := by
  apply WeakSpace.isCompact_iff_isSeqCompact.mpr
  intro u hu
  let f (n : ℕ) := (toWeakSpace ℝ X).symm (u n)
  have hsub : Set.range f ⊆ closure (convexHull ℝ F) := by
    rintro _ ⟨n, rfl⟩
    have hn : u n ∈ closure (toWeakSpace ℝ X '' convexHull ℝ F) :=
      closure_mono (Set.image_mono (subset_convexHull ℝ F)) (hu n)
    rw [← (convex_convexHull ℝ F).toWeakSpace_closure ℝ] at hn
    obtain ⟨x, hx, heq⟩ := hn
    have hfx : f n = x := (toWeakSpace ℝ X).symm_apply_eq.mpr heq.symm
    rwa [hfx]
  have ha : AlmostOrderBounded (Set.range f) := by
    intro ε hε
    obtain ⟨v, hv, htail⟩ := hF.weakClosure ε hε
    exact ⟨v, hv, Set.forall_mem_range.mpr fun n ↦ htail (f n) (hu n)⟩
  have hc := isCompact_weakClosure_range_iff_almostOrderBounded
    ((isBounded_convexHull.mpr hb).closure.subset hsub) |>.mpr ha
  obtain ⟨x, _, k, hk, hlim⟩ := WeakSpace.isCompact_iff_isSeqCompact.mp hc
    (fun n ↦ subset_closure (Set.mem_image_of_mem _ (Set.mem_range_self n : f n ∈ Set.range f)))
  exact ⟨x, isClosed_closure.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ hu (k n)), k, hk, hlim⟩

/-- Let `a`, `u`, and `v` be elements of a real AL-space, with `u` and `v`
nonnegative. Then `‖(a - u)⁺‖ ≤ ‖(a - v)⁺‖ + (‖(u ⊔ a) ⊓ v‖ - ‖u ⊓ v‖)`. -/
private lemma norm_tail_le_truncated_sup_increment
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [ALSpace X]
    {a u v : X} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖(a - u)⁺‖ ≤ ‖(a - v)⁺‖ + (‖(u ⊔ a) ⊓ v‖ - ‖u ⊓ v‖) := by
  let d := (u ⊔ a) ⊓ v - u ⊓ v
  have hd : 0 ≤ d := sub_nonneg.mpr (inf_le_inf_right _ le_sup_left)
  have hnorm := ALSpace.norm_add_eq_of_nonneg hd (le_inf hu hv)
  have hsum : d + u ⊓ v = (u ⊔ a) ⊓ v := sub_add_cancel _ _
  rw [hsum] at hnorm
  have hle : ‖(a - u)⁺‖ ≤ ‖(a - v)⁺ + d‖ := by
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (add_nonneg (posPart_nonneg _) hd)]
    dsimp [d]
    llarith
  linarith [hle.trans (norm_add_le (a - v)⁺ d)]

/-- Let `F` be a subset of a real normed vector lattice that is not almost
order bounded. Then there exist `ε > 0`, a sequence `(fₙ)` in `F`, and a
sequence `(uₙ)` of nonnegative elements such that `uₙ₊₁ = uₙ ⊔ |fₙ|` and
`‖(|fₙ| - uₙ)⁺‖ > ε` for every `n`. -/
private lemma exists_large_running_tails {X : Type*} [NormedAddCommGroup X] [Lattice X]
    {F : Set X} (hF : ¬ AlmostOrderBounded F) :
    ∃ ε > (0 : ℝ), ∃ f u : ℕ → X, (∀ n, f n ∈ F) ∧ (∀ n, 0 ≤ u n) ∧
      (∀ n, u (n + 1) = u n ⊔ |f n|) ∧ ∀ n, ε < ‖(|f n| - u n)⁺‖ := by
  classical
  unfold AlmostOrderBounded at hF
  push Not at hF
  obtain ⟨ε, hε, hbad⟩ := hF
  let pick (v : {x : X // 0 ≤ x}) := (hbad v.1 v.2).choose
  let step (v : {x : X // 0 ≤ x}) : {x : X // 0 ≤ x} :=
    ⟨v.1 ⊔ |pick v|, v.2.trans le_sup_left⟩
  let u : ℕ → {x : X // 0 ≤ x} := Nat.rec ⟨0, le_rfl⟩ (fun _ v ↦ step v)
  exact ⟨ε, hε, fun n ↦ pick (u n), fun n ↦ (u n).1,
    fun n ↦ (hbad (u n).1 (u n).2).choose_spec.1, fun n ↦ (u n).2,
    fun _ ↦ rfl, fun n ↦ (hbad (u n).1 (u n).2).choose_spec.2⟩

/-- Let `F` be a subset of a real AL-space. If `F` is not almost order bounded,
then there is a sequence `(fₙ)` in `F` whose range is not almost order bounded. -/
theorem ALSpace.exists_sequence_of_not_almostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [ALSpace X]
    {F : Set X} (hF : ¬ AlmostOrderBounded F) :
    ∃ f : ℕ → X, Set.range f ⊆ F ∧ ¬ AlmostOrderBounded (Set.range f) := by
  obtain ⟨ε, hε, f, u, hf, hu, hstep, hlarge⟩ := exists_large_running_tails hF
  refine ⟨f, Set.range_subset_iff.mpr hf, fun ha ↦ ?_⟩
  obtain ⟨v, hv, htail⟩ := ha (ε / 2) (half_pos hε)
  have hg (n : ℕ) : (n : ℝ) * (ε / 2) ≤ ‖u n ⊓ v‖ := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul] using norm_nonneg (u 0 ⊓ v)
    | succ n ih =>
      have h := norm_tail_le_truncated_sup_increment (a := |f n|) (hu n) hv
      rw [← hstep n] at h
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [hlarge n, htail (f n) (Set.mem_range_self n)]
  obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ / (ε / 2))
  have hbound : ‖u n ⊓ v‖ ≤ ‖v‖ := by
    apply norm_le_norm_of_abs_le_abs
    rw [abs_of_nonneg (le_inf (hu n) hv), abs_of_nonneg hv]
    exact inf_le_right
  exact (not_lt_of_ge ((hg n).trans hbound)) ((div_lt_iff₀ (half_pos hε)).mp hn)

/-- Let `E` be a real AL-space and let `F` be a norm-bounded subset of `E`.
Then `F` is relatively weakly compact if and only if `F` is almost order
bounded. -/
theorem ALSpace.isCompact_weakClosure_iff_almostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [ALSpace X]
    {F : Set X} (hb : Bornology.IsBounded F) :
    IsCompact (closure (toWeakSpace ℝ X '' F)) ↔ AlmostOrderBounded F := by
  refine ⟨fun hc ↦ ?_, isCompact_weakClosure_of_almostOrderBounded hb⟩
  by_contra ha
  obtain ⟨f, hf, hbad⟩ := exists_sequence_of_not_almostOrderBounded ha
  apply hbad
  apply (isCompact_weakClosure_range_iff_almostOrderBounded (hb.subset hf)).mp
  exact hc.of_isClosed_subset isClosed_closure (closure_mono (Set.image_mono hf))

/-- Let `B` be a band in a real AL-space `X`. Then there is a continuous
linear map `R : X →L[ℝ] B.toVectorSublattice` such that `R (b : X) = b`
for every `b : B.toVectorSublattice`. -/
private lemma exists_band_retraction {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [ALSpace X] (B : Band X) :
    ∃ R : X →L[ℝ] B.toVectorSublattice, ∀ b : B.toVectorSublattice, R (b : X) = b := by
  obtain ⟨P, hP⟩ := HasProjectionProperty.exists_projectionBand B
  obtain rfl : P.toBand = B := SetLike.ext' hP
  let T := VecLatHom.ofIsVecLatHom P.bandProjection P.bandProjection_isVecLatHom
  refine ⟨T.toContinuousLinearMap.codRestrict P.toBand.toSubmodule P.bandProjection_mem, ?_⟩
  intro b
  exact Subtype.ext (P.bandProjection_eq_of_mem b.property)

universe u

/-- Let `F` be a norm-bounded subset of a real AL-space `X` that is not almost
order bounded. Then there exist a finite measure `ν`, a norm-bounded set
`H ⊆ L¹(ν)` whose representatives are not equi-integrable, and an isometric
lattice embedding `J : L¹(ν) → X` such that `J '' H ⊆ F`. Moreover, `J` admits
a continuous linear left inverse `P : X → L¹(ν)`. -/
private lemma exists_finite_model_witness {X : Type u} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [ALSpace X] {F : Set X} (hb : Bornology.IsBounded F)
    (ha : ¬ AlmostOrderBounded F) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ν : Measure Ω), IsFiniteMeasure ν ∧
      ∃ (H : Set (Lp ℝ 1 ν)) (J : VecLatHom (Lp ℝ 1 ν) X) (P : X →L[ℝ] Lp ℝ 1 ν),
        Bornology.IsBounded H ∧ ¬ UnifIntegrable (fun x : H ↦ ⇑x.1) 1 ν ∧
        J '' H ⊆ F ∧ (∀ x, ‖J x‖ = ‖x‖) ∧ Function.LeftInverse P J := by
  obtain ⟨f, hf, hbad⟩ := ALSpace.exists_sequence_of_not_almostOrderBounded ha
  obtain ⟨a, _, hB, Ω, mΩ, ν, hν, ⟨e⟩⟩ :=
    ALSpace.exists_principalBand_L1_model_of_isBounded (hb.subset hf)
  let B := Band.principal a
  let g (n : ℕ) : B.toVectorSublattice := ⟨f n, hB (Set.mem_range_self n)⟩
  have hg : Bornology.IsBounded (Set.range g) :=
    Metric.isBounded_range_iff.mpr ((Metric.isBounded_range_iff (f := f)).mp (hb.subset hf))
  have hH : Bornology.IsBounded (e '' Set.range g) :=
    e.toLinearIsometryEquiv.isometry.lipschitzWith.isBounded_image hg
  obtain ⟨R, hR⟩ := exists_band_retraction B
  refine ⟨Ω, mΩ, ν, hν, e '' Set.range g, B.toVectorSublattice.subtype.comp
    e.symm.toVecLatEquiv.toVecLatHom, e.toContinuousLinearEquiv.toContinuousLinearMap.comp R,
    hH, ?_, ?_, e.symm.toLinearIsometryEquiv.norm_map, ?_⟩
  · intro hui
    have h := e.almostOrderBounded_image_iff.mp
      ((Lp.almostOrderBounded_iff_unifIntegrable hH).2 hui)
    apply hbad
    intro ε hε
    obtain ⟨v, hv, htail⟩ := h ε hε
    exact ⟨(v : X), hv, Set.forall_mem_range.mpr fun n ↦ htail _ (Set.mem_range_self n)⟩
  · rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    change (e.toLinearIsometryEquiv.symm (e.toLinearIsometryEquiv (g n)) : X) ∈ F
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hf (Set.mem_range_self n)
  · intro x
    change e.toLinearIsometryEquiv (R (e.symm x : X)) = x
    rw [hR]
    exact e.toLinearIsometryEquiv.apply_symm_apply x

/-- Let `F` be a norm-bounded subset of a real AL-space `X`. If `F` is not
almost order bounded, then it contains a sequence `(fₙ)` equivalent to the
canonical basis of real `ℓ¹` whose norm-closed linear span is complemented
in `X`. -/
theorem ALSpace.exists_complemented_l1_sequence_of_not_almostOrderBounded
    {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [ALSpace X]
    {F : Set X} (hb : Bornology.IsBounded F) (ha : ¬ AlmostOrderBounded F) :
    ∃ f : ℕ → X, (∀ n, f n ∈ F) ∧
      ∃ e : ℓ¹(ℕ, ℝ) ≃L[ℝ] (Submodule.span ℝ (Set.range f)).topologicalClosure,
        (∀ n : ℕ, (e (lp.single 1 n (1 : ℝ)) : X) = f n) ∧
        (Submodule.span ℝ (Set.range f)).topologicalClosure.ClosedComplemented := by
  obtain ⟨Ω, mΩ, ν, hν, H, J, P, hH, hui, hJF, _, hleft⟩ := exists_finite_model_witness hb ha
  obtain ⟨f, hf, e, he, R, hR⟩ := Lp.exists_complemented_l1_sequence_of_not_unifIntegrable hH hui
  have hmem (n : ℕ) := hJF (Set.mem_image_of_mem J (hf n))
  refine ⟨fun n ↦ J (f n), hmem, ?_⟩
  apply ContinuousLinearMap.exists_equiv_span_closure_of_norm_basis_error_le
    _ (hb.subset (Set.range_subset_iff.mpr hmem)) ((e.symm.toContinuousLinearMap.comp R).comp P)
    (δ := 0) le_rfl zero_lt_one
  intro n
  change ‖e.symm (R (P (J (f n)))) - lp.single 1 n (1 : ℝ)‖ ≤ 0
  rw [hleft, ← he n, hR, ContinuousLinearEquiv.symm_apply_apply, sub_self, norm_zero]

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Let `μ` be a measure and let `F` be a norm-bounded subset of real `L¹(μ)`.
Suppose that for every pairwise disjoint sequence `(Aₙ)` of measurable sets,
`∫ x in Aₙ, |f(x)| ∂μ` tends to zero uniformly for `f ∈ F`.
Then `F` is almost order bounded. -/
theorem almostOrderBounded_of_disjoint_set_test {F : Set (Lp ℝ 1 μ)} (hb : Bornology.IsBounded F)
    (htest : ∀ s : ℕ → Set α, (∀ n, MeasurableSet (s n)) →
      Pairwise (fun i j ↦ Disjoint (s i) (s j)) →
      TendstoUniformly (fun n (x : F) ↦ ∫ a in s n, ‖x.1 a‖ ∂μ) (fun _ ↦ 0) Filter.atTop) :
    AlmostOrderBounded F := by
  by_contra ha
  obtain ⟨Ω, mΩ, ν, hν, H, J, _, hH, hui, hJF, hnorm, _⟩ := exists_finite_model_witness hb ha
  obtain ⟨c, hc, f, g, h, hf, heq, hd, _, hgh, hlarge⟩ :=
    exists_splitting_of_not_unifIntegrable hH hui
  have hmap {x y : Lp ℝ 1 ν} (hxy : IsVLDisjoint x y) : IsVLDisjoint (J x) (J y) := by
    change |J x| ⊓ |J y| = 0
    rw [← J.map_abs, ← J.map_abs]
    exact J.map_disjoint hxy
  obtain ⟨s, hs, hdisj, hsupp⟩ := exists_pairwise_disjoint_supports
    (f := fun n ↦ J (g n)) (fun _ _ hij ↦ hmap (hd hij))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp (htest s hs hdisj) c hc).exists
  have hsmall := hn ⟨J (f n), hJF (Set.mem_image_of_mem J (hf n))⟩
  rw [dist_zero_left, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    at hsmall
  have hdecomp : J (f n) = J (g n) + J (h n) := by rw [heq n, map_add]
  have hle := norm_fragment_le_setIntegral hdecomp (hmap (hgh n)) (hs n) (hsupp n)
  rw [hnorm] at hle
  exact (not_lt_of_ge ((hlarge n).trans hle)) hsmall

open scoped ENNReal

/-- **Dunford–Pettis theorem for arbitrary measures.** Let `μ` be a measure
and let `F` be a norm-bounded subset of real `L¹(μ)`.
The following conditions are equivalent.

* (i) `F` is relatively weakly compact.
* (iii) `F` is almost order bounded.
* (iv) `F` contains no sequence equivalent to the canonical basis of `ℓ¹`.
* (v) `F` contains no sequence equivalent to the canonical basis of `ℓ¹`
  whose closed linear span is complemented in `L¹(μ)`.
* (vi) For every pairwise disjoint sequence `(Aₙ)` of measurable sets,
  `∫ x in Aₙ, |f(x)| ∂μ` tends to zero uniformly for `f ∈ F`.
* (vii) For every norm-bounded, pairwise disjoint sequence `(gₙ)` of nonnegative
  elements of `L∞(μ)`, `∫ x, f(x) * gₙ(x) ∂μ` tends to zero uniformly
  for `f ∈ F`. -/
theorem dunford_pettis_general {F : Set (Lp ℝ 1 μ)} (hb : Bornology.IsBounded F) :
    List.TFAE [
      IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 μ) '' F)),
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
        TendstoUniformly (fun n (f : F) ↦ ∫ a in s n, ‖f.1 a‖ ∂μ) (fun _ ↦ 0) Filter.atTop),
      (∀ g : ℕ → Lp ℝ ∞ μ, Bornology.IsBounded (Set.range g) →
        (∀ n, 0 ≤ g n) → Pairwise (fun i j ↦ IsVLDisjoint (g i) (g j)) →
        TendstoUniformly
          (fun n (f : F) ↦ (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 (g n) f.1)
          (fun _ ↦ 0) Filter.atTop)] := by
  tfae_have 1 ↔ 2 := ALSpace.isCompact_weakClosure_iff_almostOrderBounded hb
  tfae_have 1 → 3 := WeakSpace.not_exists_l1_sequence_of_isCompact_closure
  tfae_have 3 → 4 := by
    rintro h ⟨f, hf, e, he, _⟩
    exact h ⟨f, hf, e, he⟩
  tfae_have 4 → 2 := fun h ↦ by
    by_contra ha
    exact h (ALSpace.exists_complemented_l1_sequence_of_not_almostOrderBounded hb ha)
  tfae_have 2 → 5 := fun h _ hs hd ↦
    tendstoUniformly_setIntegral_norm_of_almostOrderBounded h hs hd
  tfae_have 5 → 2 := almostOrderBounded_of_disjoint_set_test hb
  tfae_have 5 → 6 := fun h _ hbounded _ hd ↦
    tendstoUniformly_pairing_of_disjoint_set_test h hbounded hd
  tfae_have 6 → 5 := fun h _ hs hd ↦
    tendstoUniformly_setIntegral_norm_of_positive_pairing_test h hs hd
  tfae_finish

end MeasureTheory.Lp
