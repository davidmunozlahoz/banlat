/-
Authors: Pedro Tradacete
-/

import BanLat.Fatou.Basic
import BanLat.OrderContinuous.Basic

/-!
# Order continuous norms have the Fatou property

Every order continuous lattice norm has the Fatou property.-/

open Set

universe u

variable {X : Type u} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [NormedVectorLattice X]

/-- Every order continuous lattice norm has the Fatou property. -/
instance (priority := 100) IsOrderContinuousNorm.toIsFatouNorm [IsOrderContinuousNorm X] :
    IsFatouNorm X where
  norm_le_of_isLUB {s} {x} {r} hne hdir _ hx hr := by
    let : Nonempty s := hne.to_subtype
    let : IsDirected s (· ≤ ·) := ⟨hdir.directed_val⟩
    exact le_of_tendsto'
      (tendsto_of_orderConvergesTo_of_isOrderContinuousNorm
        (orderConvergesTo_of_monotone_isLUB (u := ((↑) : s → X))
          (fun _ _ h ↦ h) (Subtype.range_coe.symm ▸ hx))).norm
      (fun y ↦ hr y y.property)
