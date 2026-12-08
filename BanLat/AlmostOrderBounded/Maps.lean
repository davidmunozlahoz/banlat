/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.AlmostOrderBounded
import BanLat.Operators.Hom

/-!
# Almost order boundedness under lattice isometries

Let `e : X ≃ Y` be a lattice isometry between Banach lattices and let `F`
be a subset of `X`. The theorem `BanachLatEquiv.almostOrderBounded_image_iff`
shows that `F` is almost order bounded in `X` if and only if its image
`e '' F` is almost order bounded in `Y`.
-/

namespace BanachLatEquiv

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [Lattice X] [Lattice Y] [IsOrderedAddMonoid X] [IsOrderedAddMonoid Y]
  [BanachLattice X] [BanachLattice Y]

/-- Let `e` be a Banach-lattice isometry from `X` to `Y` and let `F` be an
almost order bounded subset of `X`. Then `e '' F` is almost order bounded
in `Y`. -/
private lemma almostOrderBounded_image (e : BanachLatEquiv X Y) {F : Set X}
    (hF : AlmostOrderBounded F) : AlmostOrderBounded (e '' F) := by
  let T := e.toVecLatEquiv.toVecLatHom
  intro ε hε
  obtain ⟨u, hu, htail⟩ := hF ε hε
  refine ⟨e u, T.map_nonneg hu, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change ‖(|T x| - T u)⁺‖ ≤ ε
  rw [← T.map_abs, ← map_sub, ← T.map_posPart]
  exact (e.toLinearIsometryEquiv.norm_map _).trans_le (htail x hx)

/-- Let `e` be a Banach-lattice isometry from `X` onto `Y` and let `F` be a
subset of `X`. Then `F` is almost order bounded in `X` if and only if `e '' F`
is almost order bounded in `Y`. -/
theorem almostOrderBounded_image_iff (e : BanachLatEquiv X Y) {F : Set X} :
    AlmostOrderBounded (e '' F) ↔ AlmostOrderBounded F := by
  refine ⟨fun h ↦ ?_, almostOrderBounded_image e⟩
  have hback := almostOrderBounded_image e.symm h
  change AlmostOrderBounded
    (e.toLinearIsometryEquiv.symm '' (e.toLinearIsometryEquiv '' F)) at hback
  simpa only [Set.image_image, LinearIsometryEquiv.symm_apply_apply, Set.image_id'] using hback

end BanachLatEquiv
