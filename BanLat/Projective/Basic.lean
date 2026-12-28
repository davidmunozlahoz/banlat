/-
Authors: Pedro Tradacete
-/

import BanLat.Operators.Hom
import BanLat.Preliminaries.Quotient

/-!
# Projective Banach lattices

Projectivity with a constant requires lattice homomorphisms to lift through Banach
lattice quotients with operator norm at most that constant times the original operator norm.
A Banach lattice is projective if such a constant exists. A closed sublattice of a projective
Banach lattice which is complemented via a lattice homomorphism is projective.
-/

noncomputable section

universe u v w

namespace BanachLattice

variable (X : Type u) [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]

/-- `X` is projective with constant `C` if every lattice homomorphism from `X` into a Banach
lattice quotient can be lifted to a lattice homomorphism with operator norm at most `C` times the
original operator norm. -/
structure IsProjectiveWithConstant (C : ℝ) : Prop where
  one_le : 1 ≤ C
  exists_lift : ∀ (Y Z : Type v) [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [Lattice Y] [Lattice Z] [IsOrderedAddMonoid Y] [IsOrderedAddMonoid Z]
    [BanachLattice Y] [BanachLattice Z] (q : Y →L[ℝ] Z),
    IsVecLatHom q → NormedAddGroupHom.IsQuotient q.toNormedAddGroupHom →
    ∀ (T : X →L[ℝ] Z), IsVecLatHom T →
      ∃ S : X →L[ℝ] Y, IsVecLatHom S ∧ q.comp S = T ∧ ‖S‖ ≤ C * ‖T‖

/-- A Banach lattice is projective if there is a constant `C ≥ 1` for which every lattice
homomorphism into a Banach lattice quotient can be lifted to a lattice homomorphism with operator
norm at most `C` times the original operator norm. -/
def IsProjective : Prop := ∃ C : ℝ, IsProjectiveWithConstant.{u, v} X C

variable {X}

/-- A projectivity constant can be replaced by any larger constant. -/
theorem IsProjectiveWithConstant.mono {C D : ℝ}
    (h : IsProjectiveWithConstant.{u, v} X C) (hCD : C ≤ D) :
    IsProjectiveWithConstant.{u, v} X D :=
  ⟨h.one_le.trans hCD, fun Y Z _ _ _ _ _ _ _ _ q hq hquot T hT ↦
    let ⟨S, hS, hqS, hnorm⟩ := h.exists_lift Y Z q hq hquot T hT
    ⟨S, hS, hqS, hnorm.trans (mul_le_mul_of_nonneg_right hCD (norm_nonneg T))⟩⟩

variable {Y : Type w} [NormedAddCommGroup Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [BanachLattice Y]

/-- If `Y` is a projective Banach lattice, `i: X →L[ℝ] Y` and `r: Y →L[ℝ] X` are lattice
homomorphisms such that `r ∘ i = id_X`, then `X` is projective with constant bounded by the product
of the projectivity constant of `Y` and the operator norms of the two lattice homomorphisms. -/
theorem IsProjectiveWithConstant.of_retract {C D : ℝ}
    (h : IsProjectiveWithConstant.{w, v} Y C)
    (i : X →L[ℝ] Y) (r : Y →L[ℝ] X) (hi : IsVecLatHom i) (hr : IsVecLatHom r)
    (hri : Function.LeftInverse r i) (hD : 1 ≤ D) (hbound : C * ‖r‖ * ‖i‖ ≤ D) :
    IsProjectiveWithConstant.{u, v} X D :=
  ⟨hD, fun E F _ _ _ _ _ _ _ _ q hq hquot T hT ↦
    let ⟨L, hL, hqL, hnorm⟩ := h.exists_lift E F q hq hquot (T.comp r)
      ((VecLatHom.ofIsVecLatHom T hT).comp (VecLatHom.ofIsVecLatHom r hr)).isVecLatHom
    ⟨L.comp i,
      ((VecLatHom.ofIsVecLatHom L hL).comp (VecLatHom.ofIsVecLatHom i hi)).isVecLatHom,
      ContinuousLinearMap.ext fun x ↦
        (DFunLike.congr_fun hqL (i x)).trans (congrArg T (hri x)),
      calc
        ‖L.comp i‖ ≤ C * ‖T.comp r‖ * ‖i‖ :=
          (L.opNorm_comp_le i).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg i))
        _ ≤ C * (‖T‖ * ‖r‖) * ‖i‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (T.opNorm_comp_le r)
            (zero_le_one.trans h.one_le)) (norm_nonneg i)
        _ = (C * ‖r‖ * ‖i‖) * ‖T‖ := by ac_rfl
        _ ≤ D * ‖T‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg T)⟩⟩

/-- Projectivity passes to Banach lattice homomorphism retracts. -/
theorem IsProjective.of_retract (h : IsProjective.{w, v} Y)
    (i : X →L[ℝ] Y) (r : Y →L[ℝ] X) (hi : IsVecLatHom i) (hr : IsVecLatHom r)
    (hri : Function.LeftInverse r i) : IsProjective.{u, v} X :=
  let ⟨C, hC⟩ := h
  ⟨max 1 (C * ‖r‖ * ‖i‖),
    hC.of_retract i r hi hr hri (le_max_left _ _) (le_max_right _ _)⟩

end BanachLattice
