/-
Authors: Pedro Tradacete
-/

import BanLat.Operators.OrderBounded
import BanLat.Substructures.Band.BandProjection.PPP

/-!
# Orthomorphisms

An orthomorphism is an order-bounded linear operator that preserves every band.
Band-preserving operators commute with band projections, and the converse holds
in spaces with the projection property, including Dedekind complete vector lattices.
Orthomorphisms are closed under the linear operations and composition.
-/

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]

/-- A linear operator preserves bands if it maps every band into itself. -/
def IsBandPreserving (T : X →ₗ[ℝ] X) : Prop :=
  ∀ (B : Band X) (x : X), x ∈ B → T x ∈ B

/-- An orthomorphism is an order-bounded linear operator that preserves every band. -/
def IsOrthomorphism (T : X →ₗ[ℝ] X) : Prop :=
  IsOrderBounded T ∧ IsBandPreserving T

namespace IsBandPreserving

/-- The identity operator preserves every band. -/
theorem id : IsBandPreserving (LinearMap.id : X →ₗ[ℝ] X) :=
  fun _ _ hx ↦ hx

/-- The zero operator preserves every band. -/
theorem zero : IsBandPreserving (0 : X →ₗ[ℝ] X) :=
  fun B _ _ ↦ B.toSubmodule.zero_mem

/-- The sum of band-preserving operators preserves every band. -/
theorem add {S T : X →ₗ[ℝ] X} (hS : IsBandPreserving S) (hT : IsBandPreserving T) :
    IsBandPreserving (S + T) :=
  fun B x hx ↦ B.toSubmodule.add_mem (hS B x hx) (hT B x hx)

/-- The negation of a band-preserving operator preserves every band. -/
theorem neg {T : X →ₗ[ℝ] X} (hT : IsBandPreserving T) : IsBandPreserving (-T) :=
  fun B x hx ↦ B.toSubmodule.neg_mem (hT B x hx)

/-- The difference of band-preserving operators preserves every band. -/
theorem sub {S T : X →ₗ[ℝ] X} (hS : IsBandPreserving S) (hT : IsBandPreserving T) :
    IsBandPreserving (S - T) :=
  fun B x hx ↦ B.toSubmodule.sub_mem (hS B x hx) (hT B x hx)

/-- Every real scalar multiple of a band-preserving operator preserves every band. -/
theorem smul {T : X →ₗ[ℝ] X} (hT : IsBandPreserving T) (r : ℝ) :
    IsBandPreserving (r • T) :=
  fun B x hx ↦ B.toSubmodule.smul_mem r (hT B x hx)

/-- The composition of band-preserving operators preserves every band. -/
theorem comp {S T : X →ₗ[ℝ] X} (hS : IsBandPreserving S) (hT : IsBandPreserving T) :
    IsBandPreserving (S ∘ₗ T) :=
  fun B x hx ↦ hS B (T x) (hT B x hx)

/-- A band-preserving operator sends a vector to a vector disjoint from everything
disjoint from the original vector. -/
theorem isVLDisjoint {T : X →ₗ[ℝ] X} (hT : IsBandPreserving T) {x y : X}
    (hxy : IsVLDisjoint x y) : IsVLDisjoint (T x) y :=
  hT (Band.disjointComplement ({y} : Set X)) x
    (fun _ hz ↦ (Set.mem_singleton_iff.mp hz).symm ▸ hxy) y rfl

/-- A band-preserving linear operator commutes with every band projection. -/
theorem commute_bandProjection {T : X →ₗ[ℝ] X} (hT : IsBandPreserving T)
    (B : ProjectionBand X) :
    T ∘ₗ B.bandProjection = B.bandProjection ∘ₗ T := by
  ext x
  have hzero := B.bandProjection_eq_zero_of_mem_dc
    (hT (Band.disjointComplement (B : Set X)) _ (B.id_sub_bandProjection_mem x))
  rw [map_sub, map_sub,
    B.bandProjection_eq_of_mem (hT B.toBand _ (B.bandProjection_mem x)),
    sub_eq_zero] at hzero
  exact hzero.symm

end IsBandPreserving

/-- In an Archimedean vector lattice, preservation of every band is equivalent
to preserving disjointness from each fixed vector. -/
theorem isBandPreserving_iff_isVLDisjoint [IsVLArchimedean X] (T : X →ₗ[ℝ] X) :
    IsBandPreserving T ↔ ∀ x y : X, IsVLDisjoint x y → IsVLDisjoint (T x) y := by
  refine ⟨fun hT _ _ hxy ↦ hT.isVLDisjoint hxy, ?_⟩
  intro hT B x hx
  exact (show T x ∈ (B : Set X) from B.eq_disjointComplement_disjointComplement ▸
    (show T x ∈ ((B : Set X)ᵈ)ᵈ from
      fun y hy ↦ hT x y (isVLDisjoint_comm.mp (hy x hx))))

/-- In a space with the projection property, preserving bands is equivalent to commuting
with every band projection. This applies in particular to Dedekind complete vector lattices. -/
theorem isBandPreserving_iff_commute_bandProjection [HasProjectionProperty X]
    (T : X →ₗ[ℝ] X) :
    IsBandPreserving T ↔ ∀ B : ProjectionBand X,
      T ∘ₗ B.bandProjection = B.bandProjection ∘ₗ T := by
  refine ⟨fun hT ↦ hT.commute_bandProjection, ?_⟩
  intro hT B x hx
  obtain ⟨P, hP⟩ := HasProjectionProperty.exists_projectionBand B
  have hxP : x ∈ (P : Set X) := hP.symm ▸ hx
  have hTx := LinearMap.congr_fun (hT P) x
  simp only [LinearMap.comp_apply, P.bandProjection_eq_of_mem hxP] at hTx
  exact (show T x ∈ (B : Set X) from hP ▸ (hTx.symm ▸ P.bandProjection_mem (T x)))

/-- In a space with the projection property, orthomorphisms are precisely the
order-bounded operators that commute with every band projection. -/
theorem isOrthomorphism_iff_commute_bandProjection [HasProjectionProperty X]
    (T : X →ₗ[ℝ] X) :
    IsOrthomorphism T ↔ IsOrderBounded T ∧ ∀ B : ProjectionBand X,
      T ∘ₗ B.bandProjection = B.bandProjection ∘ₗ T := by
  rw [IsOrthomorphism, isBandPreserving_iff_commute_bandProjection]

private lemma isOrderBounded_comp {S T : X →ₗ[ℝ] X}
    (hS : IsOrderBounded S) (hT : IsOrderBounded T) : IsOrderBounded (S ∘ₗ T) := by
  intro x hx
  obtain ⟨y, hy, hTy⟩ := hT x hx
  obtain ⟨z, hz, hSz⟩ := hS y hy
  exact ⟨z, hz, fun w hw ↦ hSz (T w) (hTy w hw)⟩

namespace IsOrthomorphism

/-- The identity operator is an orthomorphism. -/
theorem id : IsOrthomorphism (LinearMap.id : X →ₗ[ℝ] X) :=
  ⟨Positive.isOrderBounded (fun _ hx ↦ hx), IsBandPreserving.id⟩

/-- The zero operator is an orthomorphism. -/
theorem zero : IsOrthomorphism (0 : X →ₗ[ℝ] X) :=
  ⟨Positive.isOrderBounded (fun _ _ ↦ le_rfl), IsBandPreserving.zero⟩

/-- The sum of orthomorphisms is an orthomorphism. -/
theorem add {S T : X →ₗ[ℝ] X} (hS : IsOrthomorphism S) (hT : IsOrthomorphism T) :
    IsOrthomorphism (S + T) :=
  ⟨hS.1.add hT.1, hS.2.add hT.2⟩

/-- The negation of an orthomorphism is an orthomorphism. -/
theorem neg {T : X →ₗ[ℝ] X} (hT : IsOrthomorphism T) : IsOrthomorphism (-T) :=
  ⟨hT.1.neg, hT.2.neg⟩

/-- The difference of orthomorphisms is an orthomorphism. -/
theorem sub {S T : X →ₗ[ℝ] X} (hS : IsOrthomorphism S) (hT : IsOrthomorphism T) :
    IsOrthomorphism (S - T) :=
  ⟨hS.1.sub hT.1, hS.2.sub hT.2⟩

/-- Every real scalar multiple of an orthomorphism is an orthomorphism. -/
theorem smul {T : X →ₗ[ℝ] X} (hT : IsOrthomorphism T) (r : ℝ) :
    IsOrthomorphism (r • T) :=
  ⟨hT.1.smul r, hT.2.smul r⟩

/-- The composition of orthomorphisms is an orthomorphism. -/
theorem comp {S T : X →ₗ[ℝ] X} (hS : IsOrthomorphism S) (hT : IsOrthomorphism T) :
    IsOrthomorphism (S ∘ₗ T) :=
  ⟨isOrderBounded_comp hS.1 hT.1, hS.2.comp hT.2⟩

/-- Every orthomorphism commutes with every band projection. -/
theorem commute_bandProjection {T : X →ₗ[ℝ] X} (hT : IsOrthomorphism T)
    (B : ProjectionBand X) :
    T ∘ₗ B.bandProjection = B.bandProjection ∘ₗ T :=
  hT.2.commute_bandProjection B

end IsOrthomorphism
