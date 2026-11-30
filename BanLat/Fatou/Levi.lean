/-
Authors: Pedro Tradacete
-/

import BanLat.KBSpace.Basic

/-!
# The Levi property

A normed vector lattice has the Levi property if every nonempty upward directed,
norm-bounded set of positive vectors has a supremum. For Banach lattices, the KB
property is equivalent to the Levi property together with order continuity of the norm.
-/

open Set Filter Topology

universe u

/-- A normed vector lattice has the Levi property if every nonempty upward directed,
norm-bounded set of positive vectors has a supremum. -/
class HasLeviProperty (X : Type*) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [NormedVectorLattice X] : Prop where
  exists_isLUB : ∀ {s : Set X}, s.Nonempty → DirectedOn (· ≤ ·) s →
    (∀ x ∈ s, 0 ≤ x) → Bornology.IsBounded s → ∃ x, IsLUB s x

namespace IsKbSpace

variable {X : Type u} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [BanachLattice X]

/-- Every KB-space has the Levi property. -/
instance (priority := 100) toHasLeviProperty [IsKbSpace X] : HasLeviProperty X where
  exists_isLUB hne hdir hpos hb := by
    obtain ⟨x, hx⟩ := exists_isLUB_image_inclusion hne hdir hpos hb
    exact ⟨x, IsLUB.of_image BidualSpace.inclusion_le_inclusion_iff hx⟩

private lemma of_isOrderContinuousNorm_of_hasLeviProperty
    [IsOrderContinuousNorm X] [HasLeviProperty X] : IsKbSpace X := by
  refine ⟨fun hf hpos hb ↦ ?_⟩
  obtain ⟨x, hx⟩ := HasLeviProperty.exists_isLUB (range_nonempty _)
    hf.directed_le.directedOn_range (fun _ ⟨i, hi⟩ ↦ hi ▸ hpos i) hb
  exact ⟨x, tendsto_of_orderConvergesTo_of_isOrderContinuousNorm
    (orderConvergesTo_of_monotone_isLUB hf hx)⟩

/-- A Banach lattice is a KB-space exactly when its norm is order continuous and it
has the Levi property. -/
theorem iff_isOrderContinuousNorm_and_hasLeviProperty :
    IsKbSpace X ↔ IsOrderContinuousNorm X ∧ HasLeviProperty X :=
  ⟨fun h ↦ letI := h; ⟨inferInstance, inferInstance⟩,
    fun ⟨hOC, hLevi⟩ ↦
      letI := hOC
      letI := hLevi
      of_isOrderContinuousNorm_of_hasLeviProperty⟩

end IsKbSpace
