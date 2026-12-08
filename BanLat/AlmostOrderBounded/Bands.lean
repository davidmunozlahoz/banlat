/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.AlmostOrderBounded
import BanLat.Substructures.Band.BandProjection.Basic

/-!
# Almost order boundedness in projection bands

Let `B` be a projection band in a Banach lattice `X` and let `F` be a subset
of `B`. The theorem `ProjectionBand.almostOrderBounded_coe_image_iff`
shows that `F` is almost order bounded in `B` if and only if its image
under the inclusion `B → X` is almost order bounded in `X`.
-/

namespace ProjectionBand

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [NormedVectorLattice X]

/-- Let `P` be the band projection onto a projection band `B` in a Banach
lattice `X`. For every `x ∈ B` and `u ∈ X`, we have
`‖(|x| - P u)⁺‖ ≤ ‖(|x| - u)⁺‖`. -/
private lemma norm_tail_bandProjection_le (B : ProjectionBand X) {x : X} (hx : x ∈ B)
    (u : X) : ‖(|x| - B.bandProjection u)⁺‖ ≤ ‖(|x| - u)⁺‖ := by
  let T := VecLatHom.ofIsVecLatHom B.bandProjection B.bandProjection_isVecLatHom
  have hfix : T x = x := B.bandProjection_eq_of_mem hx
  have heq : T ((|x| - u)⁺) = (|x| - B.bandProjection u)⁺ := by
    change T ((|x| - u)⁺) = (|x| - T u)⁺
    rw [T.map_posPart, map_sub, T.map_abs, hfix]
  rw [← heq]
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (T.map_nonneg (posPart_nonneg _)), abs_of_nonneg (posPart_nonneg _)]
  exact Positive.le_iff.mp B.bandProjection_le_id _ (posPart_nonneg _)

/-- Let `B` be a projection band in a normed vector lattice `X` and let `F`
be a subset of `B`. Then `F` is almost order bounded in `B` if and only if
its image under the inclusion `B → X` is almost order bounded in `X`. -/
theorem almostOrderBounded_coe_image_iff (B : ProjectionBand X)
    {F : Set B.toBand.toVectorSublattice} :
    AlmostOrderBounded ((fun x : B.toBand.toVectorSublattice ↦ (x : X)) '' F) ↔
      AlmostOrderBounded F := by
  constructor
  · intro h ε hε
    obtain ⟨u, hu, htail⟩ := h ε hε
    let v : B.toBand.toVectorSublattice := ⟨B.bandProjection u, B.bandProjection_mem u⟩
    have hv : 0 ≤ v := Positive.zero_le_iff.mp B.bandProjection_nonneg u hu
    refine ⟨v, hv, fun x hx ↦ ?_⟩
    change ‖(|(x : X)| - B.bandProjection u)⁺‖ ≤ ε
    exact (norm_tail_bandProjection_le B x.property u).trans
      (htail (x : X) ⟨x, hx, rfl⟩)
  · intro h ε hε
    obtain ⟨u, hu, htail⟩ := h ε hε
    refine ⟨(u : X), hu, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change ‖(|x| - u)⁺‖ ≤ ε
    exact htail x hx

end ProjectionBand
