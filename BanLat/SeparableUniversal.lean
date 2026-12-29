/-
Authors: Pedro Tradacete
-/

import BanLat.ALSpace.Dual
import BanLat.Examples.CofK.Basic
import BanLat.Examples.Lp.Basic
import BanLat.QuasiInteriorPoint
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

/-!
# A universal separable Banach lattice

Every separable real Banach lattice embeds lattice isometrically into the space
of continuous functions from Cantor space into `L¹(0, 1)`.

A countable family of band projections in the bidual produces successive disjoint
decompositions of a quasi-interior point. We pair each fragment with a moving
interval whose length is given by evaluation at a positive functional. The spans
of these pairs form an increasing sequence of graphs of lattice isometries.
-/

noncomputable section

open MeasureTheory Set

namespace BanachLattice

local notation "Δ" => (ℕ → Bool)
local notation "μ" => volume.restrict (Ioo (0 : ℝ) 1)
local notation "L₁" => Lp ℝ 1 μ

/-! ### Moving intervals -/

/-- The indicator of `(a, b]` in `L¹(0, 1)`. A zero-length interval represents zero. -/
private def segment (a b : ℝ) : L₁ :=
  indicatorConstLp 1 measurableSet_Ioc (measure_ne_top μ (Ioc a b)) (1 : ℝ)

/-- Every interval indicator belongs to the positive cone of `L¹(0, 1)`. -/
private lemma segment_nonneg (a b : ℝ) : 0 ≤ segment a b :=
  Lp.indicatorConstLp_nonneg measurableSet_Ioc _ zero_le_one

/-- The half-open intervals `(a, b]` and `(b, c]` have disjoint indicators. -/
private lemma segment_disjoint (a b c : ℝ) :
    IsVLDisjoint (segment a b) (segment b c) :=
  Lp.indicatorConstLp_isVLDisjoint measurableSet_Ioc measurableSet_Ioc _ _
    (Ioc_disjoint_Ioc_of_le le_rfl) _ _

/-- Splitting `(a, c]` at `b` expresses its indicator as the sum of the two indicators. -/
private lemma segment_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    segment a b + segment b c = segment a c := by
  simpa only [Ioc_union_Ioc_eq_Ioc hab hbc, segment] using
    (indicatorConstLp_disjoint_union (p := 1) measurableSet_Ioc measurableSet_Ioc
      (measure_ne_top μ (Ioc a b)) (measure_ne_top μ (Ioc b c))
      (Ioc_disjoint_Ioc_of_le le_rfl) (1 : ℝ)).symm

/-- For `0 ≤ a ≤ b ≤ 1`, the `L¹` norm of the indicator of `(a, b]` is its length `b - a`. -/
private lemma norm_segment {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ‖segment a b‖ = b - a := by
  simp only [segment, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top,
    norm_one, ENNReal.toReal_one, div_one, Real.rpow_one, one_mul]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, measureReal_restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc ha hb), Real.volume_real_Ioc_of_le hab]

/-- The `L¹` distance between nested initial interval indicators is the gap between
their right endpoints. -/
private lemma dist_segment {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    dist (segment 0 b) (segment 0 a) = dist b a := by
  rw [dist_eq_norm, sub_eq_iff_eq_add'.mpr (segment_add ha hab).symm,
    norm_segment ha hab hb, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]

/-- The indicator of `(0, t]` varies continuously with respect to the norm in `L¹` as `t` ranges
over `[0, 1]`. -/
private lemma continuousOn_segment : ContinuousOn (segment 0) (Icc 0 1) := by
  refine continuousOn_iff_continuous_domRestrict.mpr (Isometry.continuous ?_)
  refine isometry_iff_dist_eq.mpr fun a b ↦ ?_
  exact (le_total b.val a.val).elim (fun h ↦ dist_segment b.property.1 h a.property.2)
    (fun h ↦ (dist_comm _ _).trans ((dist_segment a.property.1 h b.property.2).trans
      (dist_comm _ _)))

/-- For continuous functions `a b : C(Δ, ℝ)`, the continuous `L¹`-valued map on the cantor space `Δ`
 sending `t` to the indicator of `(a t, b t]`. -/
private def moving (a b : C(Δ, ℝ)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : C(Δ, L₁) where
  toFun t := segment (a t) (b t)
  continuous_toFun := by
    refine ((continuousOn_segment.comp_continuous b.continuous
      (fun t ↦ ⟨le_trans (ha t) (hab t), hb t⟩)).sub
      (continuousOn_segment.comp_continuous a.continuous
        (fun t ↦ ⟨ha t, le_trans (hab t) (hb t)⟩))).congr ?_
    exact fun t ↦ sub_eq_iff_eq_add'.mpr (segment_add (ha t) (hab t)).symm

/-! ### Positive functionals parametrized by Cantor space -/

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [NormedVectorLattice X]

/-- The positive part of the closed unit ball of the dual space `X^*` with the weak-star
topology. -/
private def dualPart (X : Type*) [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [NormedVectorLattice X] : Set (WeakDual ℝ X) :=
  {φ | ‖φ.toStrongDual‖ ≤ 1 ∧ 0 ≤ φ.toStrongDual}

/-- The positive part of the closed unit ball of the dual space `X^*` with the weak-star
topology is compact. -/
private lemma compact_dualPart : IsCompact (dualPart X) := by
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1
  simp only [Metric.closedBall, dist_zero_right, preimage_ofPred_eq] at hc
  refine hc.inter_right (show IsClosed {φ : WeakDual ℝ X | 0 ≤ φ.toStrongDual} from ?_)
  simp only [StrongDual.nonneg_iff, WeakDual.toStrongDual_apply, ofPred_forall]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (WeakDual.eval_continuous x)

/-- A family of positive functionals `\phi_t` in `X^*` of norm at most one indexed by Cantor space,
such that for every `x` in the set `s : Set X`, the map `t ↦ \phi_t(x)` is continuous and the family
 covers all restrictions of positive functionals of norm at most one to `s`. -/
private structure TestFamily (s : Set X) where
  eval : Δ → StrongDual ℝ X
  pos : ∀ t, 0 ≤ eval t
  bound : ∀ t, ‖eval t‖ ≤ 1
  cont : ∀ x ∈ s, Continuous fun t ↦ eval t x
  covers : ∀ ψ : StrongDual ℝ X, 0 ≤ ψ → ‖ψ‖ ≤ 1 → ∃ t, ∀ x ∈ s, eval t x = ψ x

/-- For countable `s : X`, there exists a family of positive functionals `\phi_t` in `X^*` of norm
at most one indexed by Cantor space, such that for every `x` in the set `s : Set X`, the map
`t ↦ \phi_t(x)` is continuous and the family covers all restrictions of positive functionals of
norm at most one to `s`. -/
private lemma exists_testFamily {s : Set X} (hs : s.Countable) :
    Nonempty (TestFamily s) := by
  let r : WeakDual ℝ X → (s → ℝ) := fun φ x ↦ φ x
  let K := r '' dualPart X
  have : Countable s := hs.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (compact_dualPart.image (continuous_pi fun x : s ↦ WeakDual.eval_continuous x.val))
  have : Nonempty K := ⟨⟨r 0, mem_image_of_mem r (show (0 : WeakDual ℝ X) ∈ dualPart X from
    ⟨by simp, StrongDual.nonneg_iff.mpr fun _ _ ↦ le_rfl⟩)⟩⟩
  let := TopologicalSpace.metrizableSpaceMetric K
  obtain ⟨π, hπ, hsurj⟩ := exists_nat_bool_continuous_surjective_of_compact K
  choose φ hφ heq using fun t ↦ (show (π t).val ∈ r '' dualPart X from (π t).property)
  refine ⟨fun t ↦ (φ t).toStrongDual, fun t ↦ (hφ t).2, fun t ↦ (hφ t).1, ?_, ?_⟩
  · intro x hx
    exact ((continuous_apply (⟨x, hx⟩ : s)).comp
      (continuous_subtype_val.comp hπ)).congr fun t ↦
        (congrFun (heq t) ⟨x, hx⟩).symm
  intro ψ hψ hnorm
  obtain ⟨t, ht⟩ := hsurj ⟨r (StrongDual.toWeakDual ψ),
    mem_image_of_mem r (show StrongDual.toWeakDual ψ ∈ dualPart X from ⟨hnorm, hψ⟩)⟩
  exact ⟨t, fun x hx ↦ congrFun ((heq t).trans (congrArg Subtype.val ht)) ⟨x, hx⟩⟩

/-! ### Disjoint families of vectors paired with their interval indicators -/

/-- The cartesian product of vector lattices with the coordinatewise order is a vector lattice. -/
local instance {Y : Type*} [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]
    [VectorLattice Y] : VectorLattice (X × Y) where

variable {s : Set X} (φ : TestFamily s)

/-- Given `s : Set X` and `φ : TestFamily s`, a pair consisting of a nonnegative vector `x ∈ s` and
a moving interval indicator whose interval at `t` has length `φ.eval t x`. -/
private def Piece (z : X × C(Δ, L₁)) : Prop :=
  z.1 ∈ s ∧ 0 ≤ z.1 ∧ ∃ a b : C(Δ, ℝ), 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    (∀ t, z.2 t = segment (a t) (b t)) ∧ ∀ t, φ.eval t z.1 = b t - a t

set_option doc.verso true in
/-- Both coordinates of a {name}`Piece` are nonnegative. -/
private lemma Piece.nonneg {φ : TestFamily s} {z : X × C(Δ, L₁)} (hz : Piece φ z) : 0 ≤ z := by
  obtain ⟨_, hx, a, b, _, _, _, h, _⟩ := hz
  exact ⟨hx, fun t ↦ (segment_nonneg (a t) (b t)).trans_eq (h t).symm⟩

set_option doc.verso true in
/-- Applying the unit functional of {lit}`L¹` to the indicator {lit}`z.2` of a {name}`Piece` gives
the interval length {lit}`φ.eval t z.1`. -/
private lemma Piece.mass {φ : TestFamily s} {z : X × C(Δ, L₁)} (hz : Piece φ z) (t : Δ) :
    ALSpace.dualUnit L₁ (z.2 t) = φ.eval t z.1 := by
  obtain ⟨_, _, a, b, ha, hab, hb, h, hφ⟩ := hz
  rw [h, ALSpace.dualUnit_apply_of_nonneg (segment_nonneg _ _),
    norm_segment (a := a t) (b := b t) (ha t) (hab t) (hb t), hφ]

variable {φ} {A : Set (X × C(Δ, L₁))}

set_option doc.verso true in
/-- Let {lit}`A ⊆ X × C(Δ, L₁)` consist of pairs satisfying {name}`Piece` for {name}`φ`.
For {lit}`(x, f) ≥ 0` in the real span of {name}`A` and {lit}`t ∈ Δ`, we have
{lit}`‖f(t)‖₁ = ψ(x)` whenever {lit}`ψ ∈ X*` agrees with {lean}`φ.eval t` on {name}`s`. -/
private lemma mass_on_span (hA : ∀ z ∈ A, Piece φ z) {z : X × C(Δ, L₁)}
    (hz : z ∈ Submodule.span ℝ A) (hn : 0 ≤ z)
    (t : Δ) (ψ : StrongDual ℝ X) (hψ : ∀ x ∈ s, φ.eval t x = ψ x) :
    ‖z.2 t‖ = ψ z.1 := by
  let L : (X × C(Δ, L₁)) →ₗ[ℝ] ℝ := (ALSpace.dualUnit L₁).toLinearMap.comp
    ((ContinuousMap.evalCLM ℝ t).toLinearMap.comp (LinearMap.snd ℝ X C(Δ, L₁)))
  rw [← ALSpace.dualUnit_apply_of_nonneg (show 0 ≤ z.2 t from hn.2 t)]
  exact LinearMap.eqOn_span (f := L) (g := ψ.toLinearMap.comp (LinearMap.fst ℝ X C(Δ, L₁)))
    (fun w hw ↦ ((hA w hw).mass t).trans (hψ w.1 (hA w hw).1)) hz

/-- The value of each functional `φ : TestFamily s` at `x : X` is at most `‖x‖`. -/
private lemma eval_le_norm (φ : TestFamily s) (t : Δ) (x : X) : φ.eval t x ≤ ‖x‖ :=
  (le_abs_self _).trans (((φ.eval t).le_of_opNorm_le (φ.bound t) x).trans_eq (one_mul _))

/-- For a positive pair `z : X × C(Δ, L₁)` in the span of `A : Set (X × C(Δ, L₁))`, we have
`‖z.2‖ = ‖z.1‖`. -/
private lemma norm_on_span_of_nonneg (hA : ∀ z ∈ A, Piece φ z) {z : X × C(Δ, L₁)}
    (hz : z ∈ Submodule.span ℝ A) (hn : 0 ≤ z) : ‖z.2‖ = ‖z.1‖ := by
  obtain ⟨ψ, hp, hb, he⟩ := StrongDual.exists_positive_dual_norming hn.1
  obtain ⟨t, ht⟩ := φ.covers ψ hp hb
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u ↦ ?_) ?_
  · exact (mass_on_span hA hz hn u (φ.eval u) (fun _ _ ↦ rfl)).trans_le
      (eval_le_norm φ u z.1)
  · exact ((mass_on_span hA hz hn t ψ ht).trans he).symm.trans_le
      (ContinuousMap.norm_coe_le_norm z.2 t)

/-- Pairwise disjoint positive pieces span a vector sublattice. -/
private lemma abs_mem_span (hA : ∀ z ∈ A, Piece φ z) (hd : A.Pairwise IsVLDisjoint)
    {z : X × C(Δ, L₁)} (hz : z ∈ Submodule.span ℝ A) : |z| ∈ Submodule.span ℝ A := by
  rw [← VectorSublattice.generated_eq_span_of_pairwise_vlDisjoint hd
    (fun w hw ↦ (hA w hw).nonneg)] at hz ⊢
  exact (VectorSublattice.generated A).abs_mem hz

/-- For every pair `z : X × C(Δ, L₁)` in the span of `A : Set (X × C(Δ, L₁))`, we have
`‖z.2‖ = ‖z.1‖`. -/
private lemma norm_on_span (hA : ∀ z ∈ A, Piece φ z) (hd : A.Pairwise IsVLDisjoint)
    {z : X × C(Δ, L₁)} (hz : z ∈ Submodule.span ℝ A) : ‖z.2‖ = ‖z.1‖ := by
  rw [← norm_abs_eq_norm z.2, ← norm_abs_eq_norm z.1]
  exact norm_on_span_of_nonneg (z := (|z.1|, |z.2|)) hA (abs_mem_span hA hd hz)
    ⟨abs_nonneg z.1, abs_nonneg z.2⟩

/-- Adjacent moving intervals give disjoint functions. -/
private lemma moving_disjoint {a b c : C(Δ, ℝ)} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1) :
    IsVLDisjoint (moving a b ha hab (hbc.trans hc))
      (moving b c (ha.trans hab) hbc hc) :=
  ContinuousMap.ext fun t ↦ segment_disjoint (a t) (b t) (c t)

/-- A band projection splits a piece into two disjoint pieces. -/
private lemma Piece.split {z : X × C(Δ, L₁)} (hz : Piece φ z) (P : ProjectionBand X)
    (hl : P.bandProjection z.1 ∈ s) (hr : z.1 - P.bandProjection z.1 ∈ s) :
    ∃ u v, Piece φ u ∧ Piece φ v ∧ IsVLDisjoint u v ∧ u + v = z ∧
      u.1 = P.bandProjection z.1 := by
  obtain ⟨_, hx, a, c, ha, _, hc, hseg, hmass⟩ := hz
  let y := P.bandProjection z.1
  have hy : 0 ≤ y := Positive.zero_le_iff.mp P.bandProjection_nonneg _ hx
  have hle : y ≤ z.1 := Positive.le_iff.mp P.bandProjection_le_id _ hx
  let b := a + (⟨fun t ↦ φ.eval t y, φ.cont y hl⟩ : C(Δ, ℝ))
  have hab : a ≤ b := le_add_of_nonneg_right
    (show (0 : C(Δ, ℝ)) ≤ _ from fun t ↦ StrongDual.apply_nonneg_of_nonneg (φ.pos t) hy)
  have hbc : b ≤ c := fun t ↦ le_sub_iff_add_le'.mp
    ((StrongDual.apply_le_apply_of_nonneg (φ.pos t) hle).trans_eq (hmass t))
  refine ⟨(y, moving a b ha hab (hbc.trans hc)),
    (z.1 - y, moving b c (ha.trans hab) hbc hc),
    ⟨hl, hy, a, b, ha, hab, hbc.trans hc, fun _ ↦ rfl, fun t ↦ (add_sub_cancel_left _ _).symm⟩,
    ⟨hr, sub_nonneg.mpr hle, b, c, ha.trans hab, hbc, hc, fun _ ↦ rfl, ?_⟩,
    Prod.ext ?_ (moving_disjoint ha hab hbc hc), Prod.ext (add_sub_cancel _ _) ?_, rfl⟩
  · intro t
    exact (map_sub (φ.eval t) z.1 y).trans
      ((congrArg (· - φ.eval t y) (hmass t)).trans (sub_add_eq_sub_sub _ _ _).symm)
  · exact isVLDisjoint_comm.mp (P.id_sub_bandProjection_mem z.1 _ (P.bandProjection_mem z.1))
  · exact ContinuousMap.ext fun t ↦
      (segment_add (hab t) (hbc t)).trans (hseg t).symm

omit [NormedVectorLattice X] in
/-- For disjoint `u`and `v`, we have `|u| ≤ |u + v|` and `|v| ≤ |u + v|`. -/
private lemma abs_le_of_mem_pair {u v w : X × C(Δ, L₁)} (hd : IsVLDisjoint u v)
    (hw : w ∈ ({u, v} : Set (X × C(Δ, L₁)))) : |w| ≤ |u + v| := by
  rw [abs_add_eq_sup_abs_of_isVLDisjoint hd]
  rcases hw with rfl | hw
  · exact le_sup_left
  · exact (congrArg (|·|) (mem_singleton_iff.mp hw)).trans_le le_sup_right

omit [NormedVectorLattice X] in
/-- Splitting each member of a disjoint family into two disjoint summands preserves
pairwise disjointness across the whole family. -/
private lemma disjoint_children (hd : A.Pairwise IsVLDisjoint) (u v : A → X × C(Δ, L₁))
    (h : ∀ i, IsVLDisjoint (u i) (v i)) (he : ∀ i, u i + v i = i.val) :
    (⋃ i, ({u i, v i} : Set (X × C(Δ, L₁)))).Pairwise IsVLDisjoint := by
  intro x hx y hy hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  by_cases hij : i = j
  · subst j
    have hp : ({u i, v i} : Set (X × C(Δ, L₁))).Pairwise IsVLDisjoint :=
      (pairwise_singleton _ _).insert fun b hb _ ↦
        (mem_singleton_iff.mp hb).symm ▸ ⟨h i, isVLDisjoint_comm.mp (h i)⟩
    exact hp hi hj hne
  · exact ((hd i.property j.property (fun e ↦ hij (Subtype.ext e))).mono_left
      ((abs_le_of_mem_pair (h i) hi).trans_eq (congrArg (|·|) (he i)))).mono_right
      ((abs_le_of_mem_pair (h j) hj).trans_eq (congrArg (|·|) (he j)))

/-- Given `φ : TestFamily s`, we define a level `G` as a linear subspace of `X × C(Δ, L₁)` that can
be spanned by disjoint pieces. -/
private def Level (φ : TestFamily s) (G : Submodule ℝ (X × C(Δ, L₁))) : Prop :=
  ∃ A, (∀ z ∈ A, Piece φ z) ∧ A.Pairwise IsVLDisjoint ∧ G = Submodule.span ℝ A

local notation "π₁" => LinearMap.fst ℝ X C(Δ, L₁)

/-- Given a level `G` in `X × C(Δ, L₁)`, and a projection band `P` in `X` such that
`P.bandProjection x ∈ s` and `x - P.bandProjection x ∈ s` for all `x ∈ s`, we define a new level
`H` containing `G`and such that `G.map (P.bandProjection.comp π₁) ≤ H.map π₁`. -/
private lemma Level.refine {G : Submodule ℝ (X × C(Δ, L₁))} (hG : Level φ G) (P : ProjectionBand X)
    (hs : ∀ x ∈ s, P.bandProjection x ∈ s ∧ x - P.bandProjection x ∈ s) :
    ∃ H, Level φ H ∧ G ≤ H ∧ G.map (P.bandProjection.comp π₁) ≤ H.map π₁ := by
  obtain ⟨A, hA, hd, rfl⟩ := hG
  choose u v hu hv hd' he hp using fun i : A ↦
    (hA i.val i.property).split P (hs _ (hA _ i.property).1).1 (hs _ (hA _ i.property).1).2
  let B := ⋃ i, ({u i, v i} : Set (X × C(Δ, L₁)))
  have hl (i : A) : u i ∈ Submodule.span ℝ B :=
    Submodule.subset_span (mem_iUnion.mpr ⟨i, Or.inl rfl⟩)
  refine ⟨Submodule.span ℝ B, ⟨B, ?_, disjoint_children hd u v hd' he, rfl⟩,
    Submodule.span_le.mpr ?_, (Submodule.map_span_le _ _ _).mpr ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact hi.elim (fun h ↦ h.symm ▸ hu i) (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hv i)
  · intro z hz
    let i : A := ⟨z, hz⟩
    exact (show u i + v i = z from he i) ▸ Submodule.add_mem _ (hl i) (Submodule.subset_span
      (mem_iUnion.mpr ⟨i, Or.inr rfl⟩))
  · exact fun z hz ↦ ⟨_, hl ⟨z, hz⟩, hp ⟨z, hz⟩⟩

/-- Given `φ : TestFamily s`, the initial graph pairs `e` with the indicators of `(0, φ.eval t e]`
form a level `G` such that `e ∈ G.map π₁`. -/
private lemma root_level (φ : TestFamily s) {e : X} (he : e ∈ s)
    (hp : 0 ≤ e) (hn : ‖e‖ ≤ 1) :
    ∃ G, Level φ G ∧ e ∈ G.map π₁ := by
  let b : C(Δ, ℝ) := ⟨fun t ↦ φ.eval t e, φ.cont _ he⟩
  have hb : 0 ≤ b := fun t ↦ StrongDual.apply_nonneg_of_nonneg (φ.pos t) hp
  have hb' : b ≤ 1 := fun t ↦ (eval_le_norm φ t e).trans hn
  let z : X × C(Δ, L₁) := (e, moving 0 b le_rfl hb hb')
  have hz : Piece φ z :=
    ⟨he, hp, 0, b, le_rfl, hb, hb', fun _ ↦ rfl, fun t ↦ (sub_zero (b t)).symm⟩
  exact ⟨_, ⟨{z}, forall_mem_singleton.mpr hz, pairwise_singleton _ _, rfl⟩,
    z, Submodule.subset_span (mem_singleton z), rfl⟩

/-- Given `e : X` and a sequence of projection bands `P`, there exists a countable subset `s` of `X`
 such that `e` is in `s` and the projections of `e` onto the bands in `P` are also in `s`. -/
private lemma countable_orbit (e : X) (P : ℕ → ProjectionBand X) :
    ∃ s : Set X, s.Countable ∧ e ∈ s ∧ ∀ n x, x ∈ s →
      (P n).bandProjection x ∈ s ∧ x - (P n).bandProjection x ∈ s := by
  let step : ℕ × Bool → X → X := fun i x ↦
    if i.2 then (P i.1).bandProjection x else x - (P i.1).bandProjection x
  let f : List (ℕ × Bool) → X := List.foldr step e
  refine ⟨range f, countable_range f, ⟨[], rfl⟩, ?_⟩
  rintro n _ ⟨l, rfl⟩
  exact ⟨⟨(n, true) :: l, rfl⟩, ⟨(n, false) :: l, rfl⟩⟩

/-- Given `e : X` of norm at most 1 and a sequence of projection bands `P`, there exists a subset
`s` of `X`, a test family `φ` on `s`, and a monotone sequence of levels `G_n` in `X × C(Δ, L₁)`
 such that `∀ n, (P n).bandProjection e ∈ (G (n + 1)).map π₁`. -/
private lemma exists_levels {e : X} (hp : 0 ≤ e) (hn : ‖e‖ ≤ 1) (P : ℕ → ProjectionBand X) :
    ∃ (s : Set X) (φ : TestFamily s) (G : ℕ → Submodule ℝ (X × C(Δ, L₁))),
      (∀ n, Level φ (G n)) ∧ Monotone G ∧ ∀ n, (P n).bandProjection e ∈ (G (n + 1)).map π₁ := by
  obtain ⟨s, hs, he, hP⟩ := countable_orbit e P
  obtain ⟨φ⟩ := exists_testFamily hs
  obtain ⟨G₀, hg, he₀⟩ := root_level φ he hp hn
  let D := {G : Submodule ℝ (X × C(Δ, L₁)) // Level φ G}
  choose next hnext hle hmap using fun n (G : D) ↦ G.property.refine (P n) (hP n)
  let g : ℕ → D := Nat.rec ⟨G₀, hg⟩ fun n G ↦ ⟨next n G, hnext n G⟩
  have hm : Monotone (fun n ↦ (g n).val) :=
    monotone_nat_of_le_succ fun n ↦ hle n (g n)
  refine ⟨s, φ, _, fun n ↦ (g n).property, hm, fun n ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := he₀
  exact hmap n (g n) ⟨z, hm (Nat.zero_le n) hz, rfl⟩

/-! ### Passing to the closed graph -/

/-- If a linear subspace of `X × C(Δ, L₁)` is such that all elements satisfy the condition
`|z| ∈ G ∧ ‖z.2‖ = ‖z.1‖`, then the same holds for all elements in its topological closure. -/
private lemma graph_closure {G : Submodule ℝ (X × C(Δ, L₁))}
    (hG : ∀ z ∈ G, |z| ∈ G ∧ ‖z.2‖ = ‖z.1‖) :
    ∀ z ∈ G.topologicalClosure, |z| ∈ G.topologicalClosure ∧ ‖z.2‖ = ‖z.1‖ := by
  have hc : Continuous (fun z : X × C(Δ, L₁) ↦ |z|) :=
    (NormedVectorLattice.lipschitzWith_abs.continuous.comp continuous_fst).prodMk
      (NormedVectorLattice.lipschitzWith_abs.continuous.comp continuous_snd)
  intro z hz
  exact ⟨map_mem_closure hc hz (fun _ hx ↦ (hG _ hx).1),
    (isClosed_eq continuous_snd.norm continuous_fst.norm).closure_subset_iff.mpr
      (fun x hx ↦ (hG x hx).2) hz⟩

/-- Let `X` be a Banach lattice and `G` a closed linear subspace of `X × C(Δ, L₁)`.
If `‖f‖ = ‖x‖` for every `(x, f) ∈ G`, then the first-coordinate projection
`π₁(G) = {x | ∃ f, (x, f) ∈ G}` is a closed linear subspace of `X`. -/
private lemma closed_fst [CompleteSpace X] {G : Submodule ℝ (X × C(Δ, L₁))}
    (hc : IsClosed (G : Set (X × C(Δ, L₁)))) (hG : ∀ z ∈ G, ‖z.2‖ = ‖z.1‖) :
    IsClosed (G.map π₁ : Set X) := by
  have : CompleteSpace G := hc.completeSpace_coe
  have hi : Isometry ((π₁).comp G.subtype) :=
    AddMonoidHomClass.isometry_of_norm ((π₁).comp G.subtype) fun z ↦
      (show ‖z.val.1‖ = ‖z.val‖ by rw [Prod.norm_def, hG _ z.property, max_self])
  rw [← Submodule.range_subtype G, ← LinearMap.range_comp]
  exact hi.isClosedEmbedding.isClosed_range

/-- Let `X` be a Banach lattice, `e ≥ 0` an element of norm at most one, and `(pₙ)` a sequence
of band projections on `X`. There exists a linear subspace `G ⊆ X × C(Δ, L₁)` such that
`π₁(G)` is closed and contains every `pₙ e`. For each `(x, f) ∈ G`, we have
`(|x|, |f|) ∈ G` and `‖f‖ = ‖x‖`. -/
private lemma exists_graph [CompleteSpace X] {e : X} (hp : 0 ≤ e) (hn : ‖e‖ ≤ 1)
    (P : ℕ → ProjectionBand X) :
    ∃ G : Submodule ℝ (X × C(Δ, L₁)), IsClosed (G.map π₁ : Set X) ∧
      (∀ n, (P n).bandProjection e ∈ G.map π₁) ∧
      ∀ z ∈ G, |z| ∈ G ∧ ‖z.2‖ = ‖z.1‖ := by
  obtain ⟨s, φ, G, hG, hm, he⟩ := exists_levels hp hn P
  have h : ∀ z ∈ ⨆ n, G n, |z| ∈ ⨆ n, G n ∧ ‖z.2‖ = ‖z.1‖ := by
    intro z hz
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed G hm.directed_le).mp hz
    obtain ⟨A, hA, hd, heq⟩ := hG n
    have hz' : z ∈ Submodule.span ℝ A := heq ▸ hn
    exact ⟨Submodule.mem_iSup_of_mem n (heq.symm ▸ abs_mem_span hA hd hz'),
      norm_on_span hA hd hz'⟩
  refine ⟨_, closed_fst (Submodule.isClosed_topologicalClosure _)
    (fun z hz ↦ (graph_closure h z hz).2), ?_, graph_closure h⟩
  exact fun n ↦ Submodule.map_mono ((le_iSup G (n + 1)).trans
    (Submodule.le_topologicalClosure _)) (he n)

/-- Let `J : Y → X` be a lattice isometry between normed vector lattices and let
`G ⊆ X × C(Δ, L₁)` be a linear subspace with `J(Y) ⊆ π₁(G)`. If every `(x, f) ∈ G` satisfies
`(|x|, |f|) ∈ G` and `‖f‖ = ‖x‖`, then there exists a lattice isometry `T : Y → C(Δ, L₁)`. -/
private lemma embedding_of_graph {Y : Type*} [NormedAddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [NormedVectorLattice Y]
    (J : VecLatHom Y X) (hJ : ∀ y, ‖J y‖ = ‖y‖) {G : Submodule ℝ (X × C(Δ, L₁))}
    (hG : ∀ z ∈ G, |z| ∈ G ∧ ‖z.2‖ = ‖z.1‖) (h : ∀ y, J y ∈ G.map π₁) :
    ∃ T : VecLatHom Y C(Δ, L₁), Isometry T := by
  have hzero : ∀ z ∈ G, z.1 = 0 → z.2 = 0 :=
    fun z hz he ↦ norm_eq_zero.mp ((hG z hz).2.trans (norm_eq_zero.mpr he))
  let f := (G.toLinearPMapAux hzero).comp (J.toLinearMap.codRestrict _ h)
  have hf (y : Y) : (J y, f y) ∈ G := Submodule.valFromGraph_mem hzero (h y)
  have habs : ∀ y, f |y| = |f y| := by
    intro y
    refine (Submodule.existsUnique_from_graph (fun {_} ↦ hzero _) (h |y|)).unique (hf _) ?_
    rw [J.map_abs]
    exact (hG _ (hf y)).1
  exact ⟨VecLatHom.ofAbs f habs, AddMonoidHomClass.isometry_of_norm f fun y ↦
    (hG _ (hf y)).2.trans (hJ y)⟩

/-! ### Approximating an order interval by fragments -/

section Remainders

variable [HasPrincipalProjectionProperty X]

/-- Projection onto the band generated by `u` recovers `u` from the disjoint sum `u + v`. -/
private lemma exists_projection_of_disjoint {u v : X} (hd : IsVLDisjoint u v) :
    ∃ P : ProjectionBand X, P.bandProjection (u + v) = u := by
  obtain ⟨P, hP⟩ := HasPrincipalProjectionProperty.exists_projectionBand u
  have hu : u ∈ (P : Set X) := hP.symm ▸ Band.subset_generated {u} (mem_singleton u)
  have hv : v ∈ disjointComplement (P : Set X) := by
    rw [hP, ← Band.disjointComplement_disjointComplement_eq_generated,
      disjointComplement_disjointComplement_disjointComplement]
    exact forall_mem_singleton.mpr (isVLDisjoint_comm.mp hd)
  exact ⟨P, by rw [map_add, P.bandProjection_eq_of_mem hu,
    P.bandProjection_eq_zero_of_mem_dc hv, add_zero]⟩

/-- Let `X` be a normed vector lattice with the principal projection property and let
`0 ≤ x ≤ e` in `X`. There exists a band projection `p` on `X` such that the remainder
`r = 2x - p e` also belongs to the order interval `[0, e]`. -/
private lemma exists_remainder {e : X} (x : Icc 0 e) :
    ∃ (P : ProjectionBand X) (r : Icc 0 e),
      r.val = (2 : ℝ) • x.val - P.bandProjection e := by
  obtain ⟨u, v, hd, _, _, hu, hv, he⟩ :=
    exists_disjoint_add_eq_add_of_hasPrincipalProjectionProperty
      x.property.1 (sub_nonneg.mpr x.property.2)
  rw [add_sub_cancel] at he
  obtain ⟨P, hP⟩ := exists_projection_of_disjoint hd
  rw [he] at hP
  refine ⟨P, ⟨(2 : ℝ) • x.val - u, ?_, ?_⟩, by rw [hP]⟩
  · simpa only [two_smul, sub_nonneg] using hu
  · rw [two_smul, sub_le_iff_le_add]
    rw [two_smul, ← add_sub_add_comm, le_sub_iff_add_le] at hv
    exact le_of_add_le_add_left (hv.trans_eq (by rw [← he]; abel))

omit [HasPrincipalProjectionProperty X] in
/-- Let `S` be a closed linear subspace of a normed vector lattice `X` and let `(rₙ)` be
a sequence in the order interval `[0, e]`. If `2rₙ - rₙ₊₁ ∈ S` for every `n`, then `r₀ ∈ S`. -/
private lemma mem_of_remainders {e : X} (r : ℕ → Icc 0 e) {S : Submodule ℝ X}
    (hS : IsClosed (S : Set X))
    (h : ∀ n, (2 : ℝ) • (r n).val - (r (n + 1)).val ∈ S) : (r 0).val ∈ S := by
  have heq (n : ℕ) : S.mkQ (r n).val = (2 : ℝ) ^ n • S.mkQ (r 0).val := by
    induction n
    · rw [pow_zero, one_smul]
    · rename_i n ih
      have hz : S.mkQ ((2 : ℝ) • (r n).val - (r (n + 1)).val) = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr (h n)
      rw [map_sub, map_smul, ih, smul_smul, ← pow_succ'] at hz
      exact (sub_eq_zero.mp hz).symm
  by_contra hn
  have hp : 0 < ‖S.mkQ (r 0).val‖ :=
    norm_pos_iff.mpr (mt (Submodule.Quotient.mk_eq_zero S).mp hn)
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (‖e‖ / ‖S.mkQ (r 0).val‖) one_lt_two
  have hb : ‖S.mkQ (r n).val‖ ≤ ‖e‖ := (Submodule.Quotient.norm_mk_le S _).trans
    (norm_le_norm_of_abs_le_abs ((abs_of_nonneg (r n).property.1).trans_le
      ((r n).property.2.trans (le_abs_self e))))
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)] at hb
  exact (not_lt.mpr hb) ((div_lt_iff₀ hp).mp hn')

/-- Let `X` be a normed vector lattice with the principal projection property and let
`0 ≤ x ≤ e` in `X`. There exists a sequence of band projections `(pₙ)` on `X` such that
`x` belongs to the closed linear span of the fragments `pₙ e`. -/
private lemma exists_projections_for_point {e x : X} (hx : x ∈ Icc 0 e) :
    ∃ P : ℕ → ProjectionBand X, ∀ S : Submodule ℝ X, IsClosed (S : Set X) →
      (∀ n, (P n).bandProjection e ∈ S) → x ∈ S := by
  choose P r hr using exists_remainder (e := e)
  let y (n : ℕ) := r^[n] ⟨x, hx⟩
  refine ⟨fun n ↦ P (y n), fun S hS h ↦ mem_of_remainders y hS fun n ↦ ?_⟩
  have hy : y (n + 1) = r (y n) := Function.iterate_succ_apply' _ _ _
  rw [hy, hr, sub_sub_cancel]
  exact h n

end Remainders

/-- Let `e` be a quasi-interior point of a normed vector lattice `X`. If a closed linear
subspace `S` of `X` contains the order interval `[0, e]`, then `S = X`. -/
private lemma mem_of_Icc_subset {e : X} (he : QuasiInteriorPoint e) {S : Submodule ℝ X}
    (hc : IsClosed (S : Set X)) (h : Icc 0 e ⊆ S) (x : X) : x ∈ S := by
  have hp (y : X) (hy : 0 ≤ y) : y ∈ S := by
    refine hc.mem_of_tendsto ((quasiInteriorPoint_iff_tendsto_inf.mp he).2 y hy) ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn₀ := le_inf hy (smul_nonneg hn'.le he.1)
    have hm : (n : ℝ)⁻¹ • (y ⊓ (n : ℝ) • e) ∈ S :=
      h ⟨smul_nonneg (inv_nonneg.mpr hn'.le) hn₀, (inv_smul_le_iff_of_pos hn').mpr
        inf_le_right⟩
    simpa only [smul_inv_smul₀ hn'.ne', SetLike.mem_coe] using S.smul_mem (n : ℝ) hm
  exact posPart_sub_negPart x ▸ S.sub_mem (hp _ (posPart_nonneg x)) (hp _ (negPart_nonneg x))

/-! ### The embedding of a separable Banach lattice -/

open BidualSpace TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [BanachLattice E] [SeparableSpace E]

/-- Let `e` be a quasi-interior point of a separable Banach lattice `E` and let
`J : E → E**` be the canonical embedding into the bidual. There exists a sequence of band
projections `(pₙ)` on `E**` such that the closed linear span of `pₙ (J e)` contains `J(E)`. -/
private lemma exists_projections_for_inclusion {e : E} (he : QuasiInteriorPoint e) :
    ∃ P : ℕ → ProjectionBand (BidualSpace E),
      ∀ S : Submodule ℝ (BidualSpace E), IsClosed (S : Set (BidualSpace E)) →
        (∀ n, (P n).bandProjection (inclusion e) ∈ S) → ∀ x : E, inclusion x ∈ S := by
  have : Nonempty (Icc 0 e) := ⟨⟨0, le_rfl, he.1⟩⟩
  let d := denseSeq (Icc 0 e)
  have hd (n : ℕ) : inclusion (d n).val ∈ Icc 0 (inclusion e) :=
    ⟨inclusion_nonneg (d n).property.1, inclusion_le_inclusion_iff.mpr (d n).property.2⟩
  choose P hP using fun n ↦ exists_projections_for_point (e := inclusion e) (hd n)
  refine ⟨fun n ↦ P n.unpair.1 n.unpair.2, fun S hc h x ↦ ?_⟩
  refine mem_of_Icc_subset he (S := S.comap inclusion.toLinearMap)
    (hc.preimage inclusion.continuous) ?_ x
  intro y hy
  refine (denseRange_denseSeq (Icc 0 e)).induction_on (p := fun z ↦ inclusion z.val ∈ S)
    ⟨y, hy⟩ (hc.preimage (inclusion.continuous.comp continuous_subtype_val)) fun n ↦ ?_
  exact hP n S hc fun m ↦ by simpa only [Nat.unpair_pair] using h (Nat.pair n m)

variable (E) in
/-- Every separable Banach lattice embeds lattice isometrically into the space of
continuous functions from Cantor space to real `L¹(0, 1)`. -/
theorem exists_isometric_vecLatHom_cantor_L1 :
    ∃ T : VecLatHom E C((ℕ → Bool), Lp ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1))),
      Isometry T := by
  obtain ⟨e, he⟩ := exists_quasiInteriorPoint_of_separable (X := E)
  obtain ⟨P, hP⟩ := exists_projections_for_inclusion he
  let c := ‖inclusion e‖ + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (norm_nonneg (inclusion e)) zero_lt_one
  have hn : ‖c⁻¹ • inclusion e‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_le_iff₀ hc, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨G, hclosed, hmem, hG⟩ := exists_graph
    (smul_nonneg (inv_nonneg.mpr hc.le) (inclusion_nonneg he.1)) hn P
  refine embedding_of_graph inclusionVecLatHom norm_inclusion hG (hP _ hclosed ?_)
  intro n
  simpa only [map_smul, smul_inv_smul₀ hc.ne'] using
    (G.map (LinearMap.fst ℝ _ _)).smul_mem c (hmem n)

end BanachLattice
