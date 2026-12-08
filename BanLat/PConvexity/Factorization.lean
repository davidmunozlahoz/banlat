/-
Authors: Pedro Tradacete
-/

import BanLat.ConvexConcaveDuality
import BanLat.QConcavity.Factorization
import BanLat.Operators.Adjoint

/-!
# Factorization of p-convex operators

A p-convex operator factors through a p-convex Banach lattice. The intermediate lattice
is obtained by restricting the dual of the q-concave factorization space of its adjoint.
-/

open scoped ENNReal

noncomputable section

universe u v w

variable {X : Type u} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]
variable {Z : Type w} [NormedAddCommGroup Z] [Lattice Z]
  [IsOrderedAddMonoid Z] [BanachLattice Z]

/-- The inverse image of the canonical copy of `X` under a lattice map into its bidual. -/
private def bidualPullback (A : Z →L[ℝ] BidualSpace X) (hA : IsVecLatHom A) :
    VectorSublattice Z where
  toSubmodule := (BidualSpace.inclusionVecLatHom (X := X)).range.toSubmodule.comap A.toLinearMap
  sup_mem' := fun {z w} hz hw ↦
    show A (z ⊔ w) ∈ (BidualSpace.inclusionVecLatHom (X := X)).range from
      (hA.map_sup' z w).symm ▸ (BidualSpace.inclusionVecLatHom (X := X)).range.sup_mem hz hw

/-- The pullback of the canonical copy of `X` under a lattice map into its bidual is closed. -/
private lemma isClosed_bidualPullback (A : Z →L[ℝ] BidualSpace X) (hA : IsVecLatHom A) :
    IsClosed (bidualPullback A hA : Set Z) :=
  (BidualSpace.inclusionLi (X := X)).isometry.isClosedEmbedding.isClosed_range.preimage A.continuous

/-- Restricting the bidual-valued map to the pullback gives a linear map with values in `X`. -/
private def pullbackProjection (A : Z →L[ℝ] BidualSpace X) (hA : IsVecLatHom A) :
    bidualPullback A hA →ₗ[ℝ] X :=
  (LinearEquiv.ofInjective (BidualSpace.inclusionVecLatHom (X := X)).toLinearMap
    (BidualSpace.inclusion_injective (X := X))).symm.toLinearMap.comp
      (LinearMap.codRestrict _
        (A.toLinearMap.comp (bidualPullback A hA).toSubmodule.subtype) (fun z ↦ z.2))

/-- Composing the pullback projection with the bidual inclusion recovers the original map. -/
private lemma inclusion_pullbackProjection (A : Z →L[ℝ] BidualSpace X) (hA : IsVecLatHom A)
    (z : bidualPullback A hA) :
    BidualSpace.inclusion (pullbackProjection A hA z) = A (z : Z) :=
  LinearEquiv.ofInjective_symm_apply (BidualSpace.inclusionVecLatHom (X := X)).toLinearMap
    (h := BidualSpace.inclusion_injective) ⟨A z, z.2⟩

/-- The pullback projection has the same norm at a vector as its bidual image. -/
private lemma norm_pullbackProjection (A : Z →L[ℝ] BidualSpace X) (hA : IsVecLatHom A)
    (z : bidualPullback A hA) : ‖pullbackProjection A hA z‖ = ‖A (z : Z)‖ :=
  (BidualSpace.norm_inclusion _).symm.trans (congrArg norm (inclusion_pullbackProjection A hA z))

/-- The projection from the closed pullback to `X` is a bounded linear map. -/
private def pullbackProjectionCLM (A : Z →L[ℝ] BidualSpace X) (hA : IsVecLatHom A) :
    bidualPullback A hA →L[ℝ] X :=
  (pullbackProjection A hA).mkContinuous ‖A‖
    (fun z ↦ (norm_pullbackProjection A hA z).trans_le (A.le_opNorm (z : Z)))

/-- The norm of the pullback projection is bounded by the norm of the bidual-valued map. -/
private lemma norm_pullbackProjectionCLM_le (A : Z →L[ℝ] BidualSpace X) (hA : IsVecLatHom A) :
    ‖pullbackProjectionCLM A hA‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A)
    (fun z ↦ (norm_pullbackProjection A hA z).trans_le (A.le_opNorm (z : Z)))

/-- The pullback projection is a lattice homomorphism. -/
private lemma pullbackProjectionCLM_isVecLatHom (A : Z →L[ℝ] BidualSpace X)
    (hA : IsVecLatHom A) : IsVecLatHom (pullbackProjectionCLM A hA) := by
  refine (VecLatHom.ofAbs (pullbackProjection A hA) ?_).isVecLatHom
  intro z
  apply BidualSpace.inclusion_injective
  rw [inclusion_pullbackProjection, BidualSpace.inclusion_abs, inclusion_pullbackProjection]
  exact (VecLatHom.ofIsVecLatHom A hA).map_abs (z : Z)

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A factorization into the bidual restricts to the closed pullback of the original lattice. -/
private lemma factorization_of_bidual {C : ℝ} (T : E →L[ℝ] X) (R : E →L[ℝ] Z)
    (A : Z →L[ℝ] BidualSpace X) (hA : IsVecLatHom A) (hZ : IsPConvexWith p 1 Z)
    (hRnorm : ‖R‖ ≤ 1) (hAnorm : ‖A‖ ≤ C) (hfact : A.comp R = BidualSpace.inclusion.comp T) :
    ∃ (W : Type w) (_ : NormedAddCommGroup W) (_ : Lattice W)
      (_ : IsOrderedAddMonoid W) (_ : BanachLattice W),
      IsPConvexWith p 1 W ∧ ∃ (R' : E →L[ℝ] W) (S' : W →L[ℝ] X),
        IsVecLatHom S' ∧ ‖R'‖ ≤ 1 ∧ ‖S'‖ ≤ C ∧ S'.comp R' = T := by
  let W := bidualPullback A hA
  let := W.banachLatticeCoe (isClosed_bidualPullback A hA)
  let R' : E →L[ℝ] W := R.codRestrict W.toSubmodule
    (fun e ↦ ⟨T e, (DFunLike.congr_fun hfact e).symm⟩)
  let S' : W →L[ℝ] X := pullbackProjectionCLM A hA
  have hR' : ‖R'‖ ≤ 1 := R'.opNorm_le_bound zero_le_one (fun e ↦
    (R.le_opNorm e).trans (mul_le_mul_of_nonneg_right hRnorm (norm_nonneg e)))
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance,
    hZ.id_sublattice W (isClosed_bidualPullback A hA), R', S',
    pullbackProjectionCLM_isVecLatHom A hA, hR',
    (norm_pullbackProjectionCLM_le A hA).trans hAnorm, ?_⟩
  ext e
  apply BidualSpace.inclusion_injective
  exact (inclusion_pullbackProjection A hA (R' e)).trans (DFunLike.congr_fun hfact e)

/-- Factoring the adjoint of a p-convex operator and restricting the dual of the q-concave
factorization lattice gives factorization through a p-convex lattice. -/
private lemma factorization_of_conjugate {q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]
    {T : E →L[ℝ] X} {C : ℝ} (hT : ConvexWith p C T) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : Lattice W)
      (_ : IsOrderedAddMonoid W) (_ : BanachLattice W),
      IsPConvexWith p 1 W ∧ ∃ (R : E →L[ℝ] W) (S : W →L[ℝ] X),
        IsVecLatHom S ∧ ‖R‖ ≤ 1 ∧ ‖S‖ ≤ C ∧ S.comp R = T := by
  have hdual : ConcaveWith q C (T.precomp ℝ : StrongDual ℝ X →L[ℝ] StrongDual ℝ E) :=
    (convexWith_iff_concaveWith_precomp (p := p) (q := q)).mp hT
  obtain ⟨V, _, _, _, _, hV, A, B, hAlat, hAdense, hAnorm, hBnorm, hfact⟩ :=
    hdual.exists_factorization
  let jE := NormedSpace.inclusionInDoubleDualLi (E := E) ℝ
  let R : E →L[ℝ] StrongDual ℝ V := (B.precomp ℝ).comp jE.toContinuousLinearMap
  let A' : StrongDual ℝ V →L[ℝ] BidualSpace X := A.precomp ℝ
  have hA' : IsVecLatHom A' := A.isVecLatHom_precomp_of_denseRange hAlat hAdense
  have hZ : IsPConvexWith p 1 (StrongDual ℝ V) :=
    (isQConcaveWith_iff_isPConvexWith_dual (p := p) (q := q)).mp hV
  have hA'norm : ‖A'‖ ≤ C := A'.opNorm_le_bound hT.1 (fun φ ↦
    (ContinuousLinearMap.opNorm_comp_le φ A).trans
      ((mul_le_mul_of_nonneg_left hAnorm (norm_nonneg φ)).trans_eq (mul_comm _ _)))
  have hRnorm : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one (fun e ↦
    (ContinuousLinearMap.opNorm_comp_le (jE e) B).trans
      ((mul_le_mul_of_nonneg_left hBnorm (norm_nonneg (jE e))).trans_eq
        ((mul_one _).trans ((jE.norm_map e).trans (one_mul _).symm))))
  refine factorization_of_bidual T R A' hA' hZ hRnorm hA'norm ?_
  ext e φ
  exact DFunLike.congr_fun (DFunLike.congr_fun hfact φ) e

/-- A p-convex operator factors through a Banach lattice with p-convexity constant one.
The first factor is contractive, and the second is a lattice homomorphism with norm at most `C`. -/
theorem ConvexWith.exists_factorization {T : E →L[ℝ] X} {C : ℝ} (hT : ConvexWith p C T) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : Lattice W)
      (_ : IsOrderedAddMonoid W) (_ : BanachLattice W),
      IsPConvexWith p 1 W ∧ ∃ (R : E →L[ℝ] W) (S : W →L[ℝ] X),
        IsVecLatHom S ∧ ‖R‖ ≤ 1 ∧ ‖S‖ ≤ C ∧ S.comp R = T := by
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  let : p.HolderConjugate q := ENNReal.holderConjugate_iff.mpr (by
    simpa only [q, inv_inv] using
      add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr (Fact.out : 1 ≤ p)))
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  exact factorization_of_conjugate (q := q) hT

/-- Every p-convex operator factors through a p-convex Banach lattice with constant one,
with a contractive first factor and the optimal bound on the norm of the second factor. -/
theorem IsPConvexOp.exists_factorization {T : E →L[ℝ] X} (hT : IsPConvexOp p T) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : Lattice W)
      (_ : IsOrderedAddMonoid W) (_ : BanachLattice W),
      IsPConvexWith p 1 W ∧ ∃ (R : E →L[ℝ] W) (S : W →L[ℝ] X),
        IsVecLatHom S ∧ ‖R‖ ≤ 1 ∧ ‖S‖ ≤ convexityConstant p T ∧ S.comp R = T :=
  hT.convexityConstant_spec.exists_factorization
