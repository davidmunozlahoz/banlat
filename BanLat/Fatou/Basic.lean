/-
Authors: Pedro Tradacete
-/

import BanLat.Normed
import BanLat.OrderContinuous.Basic

/-!
# Fatou norms

A lattice norm is Fatou when, for every directed positive set which has a supremum, the norm of
the supremum is the supremum of the norms. The weak Fatou version allows the norm of the supremum
to be bounded by a fixed factor times the supremum of the norms. Every order continuous lattice
norm has the Fatou property.
-/

open Set

universe u

/-- A lattice norm is Fatou when every directed positive set which has a supremum, the norm of the
supremum is bounded by the supremum of the norms. -/
class IsFatouNorm (X : Type u) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [NormedVectorLattice X] : Prop where
  norm_le_of_isLUB : ∀ {s : Set X} {x : X} {r : ℝ},
    s.Nonempty → DirectedOn (· ≤ ·) s → (∀ y ∈ s, 0 ≤ y) → IsLUB s x →
      (∀ y ∈ s, ‖y‖ ≤ r) → ‖x‖ ≤ r

/-- A lattice norm is weakly Fatou when there is some `K ≥ 1` such that every directed positive set
which has a supremum, the norm of the supremum is at most `K` times the supremum of the norms. -/
class IsWeakFatouNorm (X : Type u) [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [NormedVectorLattice X] : Prop where
  exists_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ {s : Set X} {x : X} {r : ℝ},
    s.Nonempty → DirectedOn (· ≤ ·) s → (∀ y ∈ s, 0 ≤ y) → IsLUB s x →
      (∀ y ∈ s, ‖y‖ ≤ r) → ‖x‖ ≤ K * r

variable {X : Type u} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [NormedVectorLattice X]

/-- Under the Fatou property, every directed positive set which has a supremum, the norm of the
supremum coincides with the supremum of the norms. -/
theorem IsFatouNorm.isLUB_norm [IsFatouNorm X] {s : Set X} {x : X}
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) (hpos : ∀ y ∈ s, 0 ≤ y)
    (hx : IsLUB s x) : IsLUB (norm '' s) ‖x‖ := by
  refine ⟨?_, fun r hr ↦ norm_le_of_isLUB hne hdir hpos hx (fun y hy ↦ hr ⟨y, hy, rfl⟩)⟩
  rintro _ ⟨y, hy, rfl⟩
  exact norm_le_norm_of_abs_le_abs
    ((abs_of_nonneg (hpos y hy)).trans_le ((hx.1 hy).trans (le_abs_self x)))

/-- Every Fatou norm is weakly Fatou with factor one. -/
instance (priority := 100) IsFatouNorm.toIsWeakFatouNorm [IsFatouNorm X] :
    IsWeakFatouNorm X where
  exists_bound := ⟨1, le_rfl, fun hne hdir hpos hx hr ↦ by
    simpa using IsFatouNorm.norm_le_of_isLUB hne hdir hpos hx hr⟩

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
