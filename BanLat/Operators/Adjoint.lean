/-
Authors: Pedro Tradacete
-/

import BanLat.Dual

/-!
# Adjoints of dense lattice homomorphisms

The adjoint of a lattice homomorphism with dense range preserves lattice operations.
-/

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]
  [NormedAddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [BanachLattice Y]

/-- A dense lattice homomorphism maps a positive order interval densely into the corresponding
interval in its codomain. -/
private lemma mem_closure_image_Icc (S : VecLatHom X Y) (hd : DenseRange S)
    {x : X} (hx : 0 ≤ x) {y : Y} (hy : y ∈ Set.Icc 0 (S x)) :
    y ∈ closure (S '' Set.Icc 0 x) := by
  let f : Y → Y := fun z ↦ (z ⊔ 0) ⊓ S x
  have hf : Continuous f := (continuous_id.sup continuous_const).inf continuous_const
  have hmem : f y ∈ closure (f '' Set.range S) :=
    hf.continuousAt.continuousWithinAt.mem_closure_image (hd y)
  have hfy : f y = y :=
    (congrArg (fun z : Y ↦ z ⊓ S x) (sup_eq_left.mpr hy.1)).trans (inf_eq_left.mpr hy.2)
  have hsub : f '' Set.range S ⊆ S '' Set.Icc 0 x := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨(z ⊔ 0) ⊓ x, ⟨le_inf le_sup_right hx, inf_le_right⟩,
      by simp only [f, map_inf, map_sup, map_zero]⟩
  exact hfy ▸ closure_mono hsub hmem

/-- Positive parts of functionals commute with pullback along a dense range lattice homomorphism,
when evaluated at a nonnegative vector. -/
private lemma precomp_posPart_apply (S : VecLatHom X Y) (hd : DenseRange S)
    (φ : StrongDual ℝ Y) {x : X} (hx : 0 ≤ x) :
    ((φ.comp S.toContinuousLinearMap)⁺) x = φ⁺ (S x) := by
  have hA : IsLUB {r : ℝ | ∃ y, 0 ≤ y ∧ y ≤ x ∧ r = φ (S y)}
      (((φ.comp S.toContinuousLinearMap)⁺) x) :=
    OrderDualSpace.isLUB_posPart_apply
      (φ := StrongDual.toOrderDualSpace (φ.comp S.toContinuousLinearMap)) hx
  have hB : IsLUB {r : ℝ | ∃ y, 0 ≤ y ∧ y ≤ S x ∧ r = φ y} (φ⁺ (S x)) :=
    OrderDualSpace.isLUB_posPart_apply (φ := StrongDual.toOrderDualSpace φ) (S.map_nonneg hx)
  refine le_antisymm (hA.2 (fun _ ⟨y, hy0, hyx, hr⟩ ↦
    hB.1 ⟨S y, S.map_nonneg hy0, S.monotone hyx, hr⟩)) (hB.2 ?_)
  rintro _ ⟨y, hy0, hyx, rfl⟩
  have hsub : S '' Set.Icc 0 x ⊆ {y | φ y ≤ ((φ.comp S.toContinuousLinearMap)⁺) x} :=
    fun _ ⟨z, hz, hzy⟩ ↦ (congrArg φ hzy).symm.trans_le (hA.1 ⟨z, hz.1, hz.2, rfl⟩)
  exact (closure_minimal hsub (isClosed_le φ.continuous continuous_const))
    (mem_closure_image_Icc S hd hx ⟨hy0, hyx⟩)

/-- Positive parts of functionals commute with pullback along a dense range lattice homomorphism. -/
private lemma precomp_posPart (S : VecLatHom X Y) (hd : DenseRange S) (φ : StrongDual ℝ Y) :
    φ⁺.comp S.toContinuousLinearMap = (φ.comp S.toContinuousLinearMap)⁺ :=
  le_antisymm (StrongDual.le_iff.mpr (fun _ hx ↦ (precomp_posPart_apply S hd φ hx).ge))
    (StrongDual.le_iff.mpr (fun _ hx ↦ (precomp_posPart_apply S hd φ hx).le))

/-- The adjoint of a lattice homomorphism with dense range is a lattice homomorphism. -/
theorem ContinuousLinearMap.isVecLatHom_precomp_of_denseRange (T : X →L[ℝ] Y)
    (hT : IsVecLatHom T) (hd : DenseRange T) :
    IsVecLatHom (T.precomp ℝ : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X) := by
  let S := VecLatHom.ofIsVecLatHom T hT
  have hpos (φ : StrongDual ℝ Y) : (T.precomp ℝ) (φ⁺) = ((T.precomp ℝ) φ)⁺ :=
    precomp_posPart S hd φ
  refine
    { map_add := (T.precomp ℝ).map_add
      map_smul := (T.precomp ℝ).map_smul
      map_sup' := fun φ ψ ↦ ?_
      map_inf' := fun φ ψ ↦ ?_ }
  · rw [sup_eq_add_posPart_sub, map_add, hpos, map_sub, ← sup_eq_add_posPart_sub]
  · rw [inf_eq_sub_posPart_sub, map_sub, hpos, map_sub, ← inf_eq_sub_posPart_sub]
