/-
Authors: Pedro Tradacete
-/

import BanLat.Operators.Complemented

/-!
# Lattice retracts and complemented sublattices

A Banach lattice is a retract by bounded lattice homomorphisms exactly when it is
lattice isomorphic to a closed lattice-complemented sublattice of the ambient lattice.
-/

noncomputable section

universe u

namespace BanachLattice

variable {X Y : Type u} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [Lattice X] [Lattice Y] [IsOrderedAddMonoid X] [IsOrderedAddMonoid Y]
  [BanachLattice X] [BanachLattice Y]

/-- If `X` is a retract of `Y` by lattice homomorphisms, then `X` is lattice isomorphic to
a closed lattice-complemented sublattice of `Y`. -/
private lemma exists_complemented_sublattice_of_retract
    (i : X →L[ℝ] Y) (r : Y →L[ℝ] X) (hi : IsVecLatHom i) (hr : IsVecLatHom r)
    (hri : Function.LeftInverse r i) :
    ∃ (H : VectorSublattice Y) (hH : IsClosed (H : Set Y)),
      letI := H.banachLatticeCoe hH
      Nonempty (VecLatEquiv X H) ∧
        ∃ C : ℝ, IsLatticeComplemented H.subtype.toContinuousLinearMap C :=
  let T := VecLatHom.ofIsVecLatHom i hi
  let H := T.range
  have hH : IsClosed (H : Set Y) :=
    (i.closedComplemented_range_of_leftInverse r hri).isClosed
  letI := H.banachLatticeCoe hH
  let e : VecLatEquiv X H :=
    { LinearEquiv.ofInjective T.toLinearMap hri.injective with
      map_sup' := fun x y ↦ Subtype.ext (map_sup T x y)
      map_inf' := fun x y ↦ Subtype.ext (map_inf T x y) }
  let p := e.toVecLatHom.toContinuousLinearMap.comp r
  ⟨H, hH, ⟨e⟩, ‖p‖, H.subtype.isVecLatHom, isometry_subtype_coe, p,
    (e.toVecLatHom.comp (VecLatHom.ofIsVecLatHom r hr)).isVecLatHom,
    fun y ↦ Subtype.ext (y.property.elim fun x hx ↦
      (congrArg (fun z ↦ i (r z)) hx.symm).trans ((congrArg i (hri x)).trans hx)), le_rfl⟩

/-- Banach lattice retracts are precisely lattice-isomorphic copies of closed
lattice-complemented sublattices. -/
theorem exists_lattice_retract_iff :
    (∃ (i : X →L[ℝ] Y) (r : Y →L[ℝ] X),
      IsVecLatHom i ∧ IsVecLatHom r ∧ Function.LeftInverse r i) ↔
    ∃ (H : VectorSublattice Y) (hH : IsClosed (H : Set Y)),
      letI := H.banachLatticeCoe hH
      Nonempty (VecLatEquiv X H) ∧
        ∃ C : ℝ, IsLatticeComplemented H.subtype.toContinuousLinearMap C := by
  constructor
  · exact fun ⟨i, r, hi, hr, hri⟩ ↦
      exists_complemented_sublattice_of_retract i r hi hr hri
  · exact fun ⟨H, hH, h⟩ ↦
      letI := H.banachLatticeCoe hH
      match h with
      | ⟨⟨e⟩, _, _, _, r, hr, hri, _⟩ =>
        let i := H.subtype.comp e.toVecLatHom
        let p := e.symm.toVecLatHom.comp (VecLatHom.ofIsVecLatHom r hr)
        ⟨i.toContinuousLinearMap, p.toContinuousLinearMap, i.isVecLatHom, p.isVecLatHom,
          fun x ↦ (congrArg e.symm (hri (e x))).trans (e.toLinearEquiv.symm_apply_apply x)⟩

end BanachLattice
