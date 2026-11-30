/-
Authors: Pedro Tradacete
-/

import BanLat.Normed

/-!
# Fatou and Nakano norms

A lattice norm is Fatou when every directed positive set which has a supremum, the norm of the
supremum is the supremum of the norms. The weak Fatou version allows a the norm of the suprema to
be bounded by a fixed factor times the supremum of the norms.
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

/-- Every Nakano norm is weakly Nakano with factor one. -/
instance (priority := 100) IsNakanoNorm.toIsWeakNakanoNorm [IsNakanoNorm X] :
    IsWeakNakanoNorm X where
  exists_bound := ⟨1, le_rfl, fun {s} {r} hne hdir hpos hb hr {ε} hε ↦ by
    simpa using IsNakanoNorm.exists_upperBound hne hdir hpos hb hr hε⟩
