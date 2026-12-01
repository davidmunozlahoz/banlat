/-
Authors: Pedro Tradacete
-/

import BanLat.DedekindCompletion.Banach
import BanLat.Fatou.Basic

/-!
# Nakano norms

A lattice norm is Nakano when directed positive order-bounded sets have upper bounds with norm
arbitrarily close to the supremum of the norms. The weak Nakano version allows the norm of the
upper bounds to be controlled by a fixed factor times the supremum of the norms. The original
norm of a Banach lattice has the Nakano property precisely when the canonical upper norm on its
Dedekind completion has the Fatou property.
-/

open Set

universe u

/-- A lattice norm is Nakano when directed positive order-bounded sets have upper bounds
with norm arbitrarily close to the supremum of the norms. -/
class IsNakanoNorm (X : Type u) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [NormedVectorLattice X] : Prop where
  exists_upperBound : ∀ {s : Set X} {r : ℝ},
    s.Nonempty → DirectedOn (· ≤ ·) s → (∀ y ∈ s, 0 ≤ y) → BddAbove s →
      (∀ y ∈ s, ‖y‖ ≤ r) → ∀ {ε : ℝ}, 0 < ε →
        ∃ x : X, 0 ≤ x ∧ x ∈ upperBounds s ∧ ‖x‖ ≤ r + ε

/-- A lattice norm is weakly Nakano when there is some `K ≥ 1` such that directed positive
order-bounded sets have upper bounds with norm at most `K` times the supremum of the norms. -/
class IsWeakNakanoNorm (X : Type u) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [NormedVectorLattice X] : Prop where
  exists_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ {s : Set X} {r : ℝ},
    s.Nonempty → DirectedOn (· ≤ ·) s → (∀ y ∈ s, 0 ≤ y) → BddAbove s →
      (∀ y ∈ s, ‖y‖ ≤ r) → ∀ {ε : ℝ}, 0 < ε →
        ∃ x : X, 0 ≤ x ∧ x ∈ upperBounds s ∧ ‖x‖ ≤ K * r + ε

section

variable {X : Type u} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [NormedVectorLattice X]

/-- Every Nakano norm is weakly Nakano with factor one. -/
instance (priority := 100) IsNakanoNorm.toIsWeakNakanoNorm [IsNakanoNorm X] :
    IsWeakNakanoNorm X where
  exists_bound := ⟨1, le_rfl, fun {s} {r} hne hdir hpos hb hr {ε} hε ↦ by
    simpa using IsNakanoNorm.exists_upperBound hne hdir hpos hb hr hε⟩

end

/-! ### Nakano norms and the Dedekind completion -/

noncomputable section

namespace DedekindCompletion

attribute [local instance] normedGroup banachLattice

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [BanachLattice X]

private def lowerElements (D : DedekindCompletion X) (s : Set D.carrier) : Set X :=
  {x | 0 ≤ x ∧ ∃ y ∈ s, D.inclusion x ≤ y}

private lemma lowerElements_nonempty (D : DedekindCompletion X) {s : Set D.carrier}
    (hne : s.Nonempty) (hpos : ∀ y ∈ s, 0 ≤ y) : (lowerElements D s).Nonempty :=
  hne.elim fun y hy ↦ ⟨0, le_rfl, y, hy, by simpa only [map_zero] using hpos y hy⟩

private lemma lowerElements_directed (D : DedekindCompletion X) {s : Set D.carrier}
    (hdir : DirectedOn (· ≤ ·) s) : DirectedOn (· ≤ ·) (lowerElements D s) := by
  rintro x ⟨hx, b, hb, hxb⟩ y ⟨hy, c, hc, hyc⟩
  exact (hdir b hb c hc).elim fun d hd ↦
    ⟨x ⊔ y, ⟨hx.trans le_sup_left, d, hd.1,
      (map_sup D.inclusion x y).trans_le
        (sup_le (hxb.trans hd.2.1) (hyc.trans hd.2.2))⟩, le_sup_left, le_sup_right⟩

private lemma lowerElements_bddAbove (D : DedekindCompletion X) {s : Set D.carrier}
    (hb : BddAbove s) : BddAbove (lowerElements D s) :=
  hb.elim fun y hy ↦ (D.majorizing y).elim fun _ ⟨⟨x, hx⟩, hyx⟩ ↦
    ⟨x, fun _ hz ↦ hz.2.elim fun _ ⟨hb, hzb⟩ ↦
      D.inclusion.le_of_map_le D.injective
        ((hzb.trans ((hy hb).trans hyx)).trans_eq hx.symm)⟩

private lemma lowerElements_norm_le (D : DedekindCompletion X) {s : Set D.carrier}
    {r : ℝ} (hpos : ∀ y ∈ s, 0 ≤ y) (hnorm : ∀ y ∈ s, ‖y‖ ≤ r) :
    ∀ x ∈ lowerElements D s, ‖x‖ ≤ r :=
  fun x ⟨hx, y, hy, hxy⟩ ↦ calc
    ‖x‖ = ‖D.inclusion x‖ := (upperNorm_inclusion D x).symm
    _ ≤ ‖y‖ := norm_le_norm_of_abs_le_abs (by
      simpa only [abs_of_nonneg (D.inclusion.map_nonneg hx), abs_of_nonneg (hpos y hy)]
        using hxy)
    _ ≤ r := hnorm y hy

private lemma upperBound_of_lowerElements (D : DedekindCompletion X) {s : Set D.carrier}
    (hpos : ∀ y ∈ s, 0 ≤ y) {x : X} (hx : x ∈ upperBounds (lowerElements D s)) :
    D.inclusion x ∈ upperBounds s := by
  refine fun y hy ↦ (D.inclusion.range.isLUB_inter_Iic D.dense D.majorizing y).2 ?_
  rintro _ ⟨⟨a, rfl⟩, hay⟩
  exact (D.inclusion.monotone (le_posPart a)).trans
    (D.inclusion.monotone (hx ⟨posPart_nonneg a, y, hy,
      (D.inclusion.map_posPart a).trans_le (sup_le hay (hpos y hy))⟩))

private lemma completion_fatou (D : DedekindCompletion X) [IsNakanoNorm X] :
    IsFatouNorm D.carrier where
  norm_le_of_isLUB {s y r} hne hdir hpos hy hr := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, hx0, hx, hxr⟩ := IsNakanoNorm.exists_upperBound
      (lowerElements_nonempty D hne hpos) (lowerElements_directed D hdir)
      (fun _ hx ↦ hx.1) (lowerElements_bddAbove D ⟨y, hy.1⟩)
      (lowerElements_norm_le D hpos hr) hε
    have hy0 : 0 ≤ y := hne.elim fun z hz ↦ (hpos z hz).trans (hy.1 hz)
    calc
      ‖y‖ ≤ ‖D.inclusion x‖ := norm_le_norm_of_abs_le_abs (by
        simpa only [abs_of_nonneg hy0, abs_of_nonneg (D.inclusion.map_nonneg hx0)]
          using hy.2 (upperBound_of_lowerElements D hpos hx))
      _ = ‖x‖ := upperNorm_inclusion D x
      _ ≤ r + ε := hxr

private lemma original_nakano (D : DedekindCompletion X) [IsFatouNorm D.carrier] :
    IsNakanoNorm X where
  exists_upperBound {s r} hne hdir hpos hb hr {ε} hε := by
    have hb' : BddAbove (D.inclusion '' s) := hb.elim fun x hx ↦
      ⟨D.inclusion x, fun _ ⟨z, hz, hzy⟩ ↦ hzy ▸ D.inclusion.monotone (hx hz)⟩
    have hy := isLUB_csSup (hne.image D.inclusion) hb'
    have hyr : ‖sSup (D.inclusion '' s)‖ ≤ r :=
      IsFatouNorm.norm_le_of_isLUB (hne.image D.inclusion) (hdir.mono_comp D.inclusion.monotone)
        (fun _ ⟨z, hz, hzy⟩ ↦ hzy ▸ D.inclusion.map_nonneg (hpos z hz)) hy
        (fun _ ⟨z, hz, hzy⟩ ↦ hzy ▸ (upperNorm_inclusion D z).trans_le (hr z hz))
    have hm : {q : ℝ | ∃ x : X, |sSup (D.inclusion '' s)| ≤ D.inclusion x ∧ ‖x‖ = q}.Nonempty :=
      (D.majorizing |sSup (D.inclusion '' s)|).elim fun _ ⟨⟨x, hx⟩, hxy⟩ ↦
        ⟨‖x‖, x, hxy.trans_eq hx.symm, rfl⟩
    obtain ⟨_, ⟨x, hxy, rfl⟩, hxr⟩ := exists_lt_of_csInf_lt hm
      ((norm_eq_sInf_majorants D _).symm.trans_lt
        (hyr.trans_lt (lt_add_of_pos_right r hε)))
    exact ⟨x, D.inclusion.le_of_map_le D.injective
      ((map_zero D.inclusion).trans_le ((abs_nonneg _).trans hxy)),
      fun z hz ↦ D.inclusion.le_of_map_le D.injective
        ((hy.1 ⟨z, hz, rfl⟩).trans ((le_abs_self _).trans hxy)), hxr.le⟩

/-- A Banach lattice norm is Nakano if and only if the canonical upper norm on its
Dedekind completion is Fatou. -/
theorem isNakanoNorm_iff_isFatouNorm (D : DedekindCompletion X) :
    IsNakanoNorm X ↔ IsFatouNorm D.carrier :=
  ⟨fun h ↦ letI := h; completion_fatou D, fun h ↦ letI := h; original_nakano D⟩

end DedekindCompletion

end
