/-
Authors: Pedro Tradacete
-/

import BanLat.LocallySolid.WithSeminorms
import BanLat.Quotient

/-!
# Normed quotients of lattice seminorms

A lattice seminorm vanishes on an order ideal. The quotient by this ideal carries
the induced lattice norm and has a Banach lattice completion.
-/

noncomputable section

namespace LatticeSeminorm

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [VectorLattice X]

/-- The kernel of a lattice seminorm is an order ideal. -/
def ker (p : LatticeSeminorm X) : OrderIdeal X :=
  OrderIdeal.ofSolid
    { carrier := {x | p.toSeminorm x = 0}
      zero_mem' := map_zero p.toSeminorm
      add_mem' := fun {x y} hx hy ↦ le_antisymm
        ((map_add_le_add p.toSeminorm x y).trans_eq
          ((congrArg₂ (fun a b : ℝ ↦ a + b) hx hy).trans (zero_add 0)))
        (apply_nonneg p.toSeminorm (x + y))
      smul_mem' := fun r x hx ↦ (map_smul_eq_mul p.toSeminorm r x).trans
        ((congrArg (fun a : ℝ ↦ ‖r‖ * a) hx).trans (mul_zero _)) }
    (fun _ y hx hy ↦ le_antisymm ((p.monotone_abs' hy).trans_eq hx)
      (apply_nonneg p.toSeminorm y))

/-- Membership in the kernel means that the seminorm vanishes. -/
@[simp]
theorem mem_ker (p : LatticeSeminorm X) (x : X) : x ∈ p.ker ↔ p.toSeminorm x = 0 := Iff.rfl

/-- The seminorm has the same value on representatives of the same kernel coset. -/
private lemma apply_eq_of_sub_mem_ker (p : LatticeSeminorm X) {x y : X}
    (h : x - y ∈ p.ker) : p.toSeminorm x = p.toSeminorm y :=
  sub_eq_zero.mp (norm_le_zero_iff.mp ((p.toSeminorm.norm_sub_map_le_sub x y).trans_eq h))

/-- The quotient by the kernel of the lattice seminorm `p`. -/
def Quotient (p : LatticeSeminorm X) : Type _ := X ⧸ p.ker.toSubmodule

/-- The seminorm quotient inherits its additive group from the algebraic quotient. -/
instance instAddCommGroupQuotient (p : LatticeSeminorm X) : AddCommGroup p.Quotient :=
  inferInstanceAs (AddCommGroup (X ⧸ p.ker.toSubmodule))

/-- The seminorm quotient carries the quotient lattice order. -/
instance instLatticeQuotient (p : LatticeSeminorm X) : Lattice p.Quotient :=
  p.ker.instQuotientLattice

/-- Addition preserves the quotient lattice order. -/
instance instIsOrderedAddMonoidQuotient (p : LatticeSeminorm X) :
    IsOrderedAddMonoid p.Quotient := p.ker.instQuotientIsOrderedAddMonoid

/-- The seminorm quotient is a vector lattice. -/
instance instVectorLatticeQuotient (p : LatticeSeminorm X) : VectorLattice p.Quotient :=
  p.ker.instQuotientVectorLattice

/-- The canonical quotient map into the seminorm quotient preserves the vector lattice
operations. -/
def mkQVecLatHom (p : LatticeSeminorm X) : VecLatHom X p.Quotient := p.ker.mkQVecLatHom

/-- The seminorm induces a well-defined real function on the quotient. -/
private def quotientNorm (p : LatticeSeminorm X) : p.Quotient → ℝ :=
  _root_.Quotient.lift p.toSeminorm
    (fun _ _ h ↦ apply_eq_of_sub_mem_ker p ((Submodule.quotientRel_def _).mp h))

/-- The induced seminorm in the quotient is a norm. -/
private def quotientAddGroupNorm (p : LatticeSeminorm X) : AddGroupNorm p.Quotient where
  toFun := quotientNorm p
  map_zero' := map_zero p.toSeminorm
  add_le' := fun a b ↦ _root_.Quotient.inductionOn₂' a b
    (fun x y ↦ map_add_le_add p.toSeminorm x y)
  neg' := fun a ↦ _root_.Quotient.inductionOn' a (fun x ↦ map_neg_eq_map p.toSeminorm x)
  eq_zero_of_map_eq_zero' := fun a ↦ _root_.Quotient.inductionOn' a
    (fun _ hx ↦ (Submodule.Quotient.mk_eq_zero p.ker.toSubmodule).mpr hx)

/-- The quotient by the kernel carries the norm induced by the lattice seminorm. -/
instance instNormedAddCommGroupQuotient (p : LatticeSeminorm X) :
    NormedAddCommGroup p.Quotient := (quotientAddGroupNorm p).toNormedAddCommGroup

/-- The norm of a quotient vector is the seminorm of any representative. -/
@[simp]
theorem norm_mkQVecLatHom (p : LatticeSeminorm X) (x : X) :
    ‖p.mkQVecLatHom x‖ = p.toSeminorm x := rfl

/-- Every vector in the seminorm quotient has a representative in the original lattice. -/
theorem mkQVecLatHom_surjective (p : LatticeSeminorm X) :
    Function.Surjective p.mkQVecLatHom := Submodule.Quotient.mk_surjective p.ker.toSubmodule

/-- Domination in the quotient order implies domination of the induced norms. -/
instance instHasSolidNormQuotient (p : LatticeSeminorm X) : HasSolidNorm p.Quotient where
  solid := by
    intro a b hab
    obtain ⟨y, rfl⟩ := p.mkQVecLatHom_surjective b
    have hhi : a ≤ p.ker.mkQ |y| :=
      (le_abs_self a).trans (hab.trans_eq (p.ker.mkQ_abs y).symm)
    have hlo : p.ker.mkQ (-|y|) ≤ a :=
      (map_neg p.ker.mkQ |y|).trans_le
        ((neg_le_neg (hab.trans_eq (p.ker.mkQ_abs y).symm)).trans
          (neg_le.mp (neg_le_abs a)))
    obtain ⟨x, hx, hxlo, hxhi⟩ :=
      p.ker.lift_between (neg_le_self (abs_nonneg y)) hlo hhi
    exact (congrArg (fun z : p.Quotient ↦ ‖z‖) hx).symm.trans_le
      (p.monotone_abs' ((abs_le_abs hxhi (neg_le.mp hxlo)).trans_eq (abs_abs y)))

/-- The quotient by the kernel of a lattice seminorm is a normed vector lattice. -/
instance instNormedVectorLatticeQuotient (p : LatticeSeminorm X) :
    NormedVectorLattice p.Quotient where
  norm_smul r a := _root_.Quotient.inductionOn' a
    (fun x ↦ map_smul_eq_mul p.toSeminorm r x)

/-- The inclusion of the normed quotient into its completion preserves lattice operations. -/
private def quotientToCompletion (p : LatticeSeminorm X) :
    VecLatHom p.Quotient (UniformSpace.Completion p.Quotient) where
  __ := (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := p.Quotient)).toLinearMap
  map_sup' := coe_sup_completion
  map_inf' := coe_inf_completion

/-- The canonical lattice homomorphism into the Banach completion of the quotient by the kernel of
a seminorm with the induced norm. -/
def toCompletion (p : LatticeSeminorm X) :
    VecLatHom X (UniformSpace.Completion p.Quotient) :=
  (quotientToCompletion p).comp p.mkQVecLatHom

/-- The canonical map into the completion realizes the lattice seminorm of an element `x` as the
norm of its image. -/
@[simp]
theorem norm_toCompletion (p : LatticeSeminorm X) (x : X) :
    ‖p.toCompletion x‖ = p.toSeminorm x := UniformSpace.Completion.norm_coe _

/-- The canonical map into the completion has dense range in the completed seminorm quotient. -/
theorem denseRange_toCompletion (p : LatticeSeminorm X) : DenseRange p.toCompletion :=
  UniformSpace.Completion.denseRange_coe.comp p.mkQVecLatHom_surjective.denseRange
    (UniformSpace.Completion.continuous_coe p.Quotient)

end LatticeSeminorm
