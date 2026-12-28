/-
Authors: Pedro Tradacete
-/

import BanLat.Free.FBLp
import BanLat.PConvexity.Factorization

/-!
# The universal property of FBLp for p-convex operators

For `1 ≤ p ≤ ∞`, a bounded linear map from a real normed space `E` to an arbitrary Banach
lattice extends to a continuous lattice homomorphism on `FBLp p E` exactly when the map is
p-convex. The extension is unique and its norm is the optimal p-convexity constant of the map.
-/

open scoped ENNReal

namespace FBLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : E →L[ℝ] X}

/-- The norm of any lattice homomorphism on `FBLp p E` extending a bounded linear map
`T : E →L[ℝ] X` is an admissible p-convexity constant for `T`. -/
private lemma convexWith_of_extension {L : FBLp p E →L[ℝ] X}
    (hL : IsVecLatHom L) (hgen : ∀ x, L (of p x) = T x) :
    ConvexWith p ‖L‖ T := by
  refine ⟨norm_nonneg _, fun n x ↦ ?_⟩
  simp only [← hgen, ← IsVecLatHom.mk'_apply hL, ← latticePSum_map]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa only [ContinuousLinearMap.id_apply, LinearIsometry.norm_map, one_mul] using
    (convexWith_id p).2 n (fun i ↦ of p (x i))

/-- A p-convex operator extends uniquely from `E` to a lattice homomorphism on `FBLp p E`.
The norm of the extension equals the optimal p-convexity constant of the operator. -/
theorem universal_property_of_isPConvexOp (hT : IsPConvexOp p T) :
    ∃ L : FBLp p E →L[ℝ] X, IsVecLatHom L ∧ (∀ x, L (of p x) = T x) ∧
      ‖L‖ = convexityConstant p T ∧
      ∀ M : FBLp p E →L[ℝ] X, IsVecLatHom M → (∀ x, M (of p x) = T x) → M = L := by
  obtain ⟨W, _, _, _, _, hW, R, S, hS, hRnorm, hSnorm, hfact⟩ := hT.exists_factorization
  obtain ⟨L, hL, hLR, hLnorm, _⟩ := universal_property p ⟨1, hW⟩ R
  have hSL : IsVecLatHom (S.comp L) :=
    ((IsVecLatHom.mk' _ hS).comp (IsVecLatHom.mk' _ hL)).isVecLatHom
  have hgen : ∀ x, (S.comp L) (of p x) = T x :=
    fun x ↦ (congrArg S (hLR x)).trans (DFunLike.congr_fun hfact x)
  have hL₁ : ‖L‖ ≤ 1 :=
    (hLnorm.trans (mul_le_of_le_one_left (norm_nonneg R) hW.convexityConstant_le)).trans hRnorm
  have hnorm : ‖S.comp L‖ ≤ convexityConstant p T :=
    calc
      ‖S.comp L‖ ≤ ‖S‖ * ‖L‖ := S.opNorm_comp_le L
      _ ≤ ‖S‖ := mul_le_of_le_one_right (norm_nonneg S) hL₁
      _ ≤ convexityConstant p T := hSnorm
  exact ⟨S.comp L, hSL, hgen,
    le_antisymm hnorm (convexWith_of_extension hSL hgen).convexityConstant_le,
    fun M hM hMT ↦ continuousLinearMap_ext p M _ hM hSL
      (fun x ↦ (hMT x).trans (hgen x).symm)⟩

/-- A bounded linear map into a Banach lattice is p-convex if and only if it extends
uniquely to a lattice homomorphism on the free p-convex Banach lattice. -/
theorem isPConvexOp_iff_existsUnique_extension :
    IsPConvexOp p T ↔ ∃! L : FBLp p E →L[ℝ] X, IsVecLatHom L ∧ ∀ x, L (of p x) = T x := by
  constructor
  · intro hT
    obtain ⟨L, hL, hgen, _, huniq⟩ := universal_property_of_isPConvexOp hT
    exact ⟨L, ⟨hL, hgen⟩, fun M hM ↦ huniq M hM.1 hM.2⟩
  · rintro ⟨L, ⟨hL, hgen⟩, _⟩
    exact ⟨‖L‖, convexWith_of_extension hL hgen⟩

end FBLp
