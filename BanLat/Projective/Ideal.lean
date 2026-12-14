/-
Authors: Pedro Tradacete
-/

import BanLat.Projective.Basic
import BanLat.Quotient

/-!
# Metric quotients by closed order ideals

The canonical lattice homomorphism onto the quotient by a closed order ideal is a
metric quotient map for the inherited quotient norm. Projectivity with a constant
therefore gives norm-controlled lattice homomorphism lifting through these quotients.
-/

noncomputable section

universe u v

namespace OrderIdeal

variable {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]

/-- The canonical projection from a Banach lattice to the quotient by a closed order ideal is a
metric quotient map. -/
theorem isQuotient_mkQ (J : OrderIdeal X) (hJ : IsClosed (J : Set X)) :
    letI := J.quotientNormedAddCommGroup hJ
    letI := J.quotientBanachLattice hJ
    NormedAddGroupHom.IsQuotient
      J.mkQVecLatHom.toContinuousLinearMap.toNormedAddGroupHom :=
  letI := J.quotientNormedAddCommGroup hJ
  letI := J.quotientBanachLattice hJ
  NormedAddGroupHom.isQuotientQuotient J.toSubmodule.toAddSubgroup

end OrderIdeal

namespace BanachLattice

variable {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [Lattice X] [Lattice Y] [IsOrderedAddMonoid X] [IsOrderedAddMonoid Y]
  [BanachLattice X] [BanachLattice Y]

/-- Projectivity with a constant lifts lattice homomorphisms through quotients by closed
order ideals with the same lifting constant. -/
theorem IsProjectiveWithConstant.exists_lift_ideal {C : ℝ}
    (h : IsProjectiveWithConstant.{u, v} X C)
    (J : OrderIdeal Y) (hJ : IsClosed (J : Set Y)) :
    letI := J.quotientNormedAddCommGroup hJ
    letI := J.quotientBanachLattice hJ
    ∀ (T : X →L[ℝ] Y ⧸ J.toSubmodule), IsVecLatHom T →
      ∃ S : X →L[ℝ] Y, IsVecLatHom S ∧
        J.mkQVecLatHom.toContinuousLinearMap.comp S = T ∧ ‖S‖ ≤ C * ‖T‖ :=
  letI := J.quotientNormedAddCommGroup hJ
  letI := J.quotientBanachLattice hJ
  fun T hT ↦ h.exists_lift Y (Y ⧸ J.toSubmodule) J.mkQVecLatHom.toContinuousLinearMap
    J.mkQVecLatHom.isVecLatHom (J.isQuotient_mkQ hJ) T hT

end BanachLattice
