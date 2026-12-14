/-
Authors: Pedro Tradacete
-/

import BanLat.Projective.Free
import BanLat.Projective.Complemented

/-!
# Projective Banach lattices as complemented sublattices

Projective Banach lattices are exactly the bounded lattice retracts of free Banach
lattices over `ℓ¹(A, ℝ)`. Equivalently, they are lattice isomorphic to
closed lattice-complemented sublattices of these free Banach lattices.
-/

noncomputable section

universe u

open scoped lp

namespace BanachLattice

variable {X : Type u} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]

/-- If a Banach lattice is projective with constant `C`, then it is a lattice retract from a free
Banach lattice over `ℓ¹`, with section norm at most its lifting constant and retraction norm at
most one. -/
theorem IsProjectiveWithConstant.exists_free_retract {C : ℝ}
    (h : IsProjectiveWithConstant.{u, u} X C) :
    ∃ (i : X →L[ℝ] FBL ℓ¹(Metric.closedBall (0 : X) 1, ℝ))
      (r : FBL ℓ¹(Metric.closedBall (0 : X) 1, ℝ) →L[ℝ] X),
      IsVecLatHom i ∧ IsVecLatHom r ∧ Function.LeftInverse r i ∧ ‖i‖ ≤ C ∧ ‖r‖ ≤ 1 := by
  obtain ⟨q, hq, hquot⟩ := exists_free_quotient X
  obtain ⟨i, hi, hqi, hnorm⟩ := h.exists_lift _ _ q hq hquot
    (ContinuousLinearMap.id ℝ X) (VecLatHom.id (X := X)).isVecLatHom
  refine ⟨i, q, hi, hq, fun x ↦ DFunLike.congr_fun hqi x, hnorm.trans ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (zero_le_one.trans h.one_le)).trans_eq (mul_one C)
  · exact q.opNorm_le_bound zero_le_one fun f ↦ by
      simpa only [ContinuousLinearMap.toNormedAddGroupHom_apply, one_mul] using hquot.norm_le f

/-- Projective Banach lattices are exactly Banach lattice retracts of free Banach
lattices over real `ℓ¹` spaces. -/
theorem isProjective_iff_exists_free_retract :
    IsProjective.{u, u} X ↔
      ∃ (A : Type u) (i : X →L[ℝ] FBL ℓ¹(A, ℝ)) (r : FBL ℓ¹(A, ℝ) →L[ℝ] X),
        IsVecLatHom i ∧ IsVecLatHom r ∧ Function.LeftInverse r i := by
  constructor
  · exact fun ⟨_, h⟩ ↦
      let ⟨i, r, hi, hr, hri, _, _⟩ := h.exists_free_retract
      ⟨Metric.closedBall (0 : X) 1, i, r, hi, hr, hri⟩
  · exact fun ⟨A, i, r, hi, hr, hri⟩ ↦
      (show IsProjective.{u, u} (FBL ℓ¹(A, ℝ)) from
        ⟨2, FBL.isProjectiveWithConstant_ellOne A one_lt_two⟩).of_retract i r hi hr hri

/-- Projective Banach lattices are exactly lattice-isomorphic copies of closed
lattice-complemented sublattices of free Banach lattices over real `ℓ¹` spaces. -/
theorem isProjective_iff_exists_latticeComplemented :
    IsProjective.{u, u} X ↔
      ∃ (A : Type u) (H : VectorSublattice (FBL ℓ¹(A, ℝ)))
        (hH : IsClosed (H : Set (FBL ℓ¹(A, ℝ)))),
        letI := H.banachLatticeCoe hH
        Nonempty (VecLatEquiv X H) ∧
          ∃ C : ℝ, IsLatticeComplemented H.subtype.toContinuousLinearMap C :=
  isProjective_iff_exists_free_retract.trans
    (exists_congr fun _ ↦ exists_lattice_retract_iff)

end BanachLattice
