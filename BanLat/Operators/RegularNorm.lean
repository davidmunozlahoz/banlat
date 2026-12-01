/-
Authors: Gonzalo Martínez-Fernández
-/

import BanLat.Operators.RieszKantorovich
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Regular norm on order-bounded operators

For a Banach lattice domain and a Dedekind complete normed lattice codomain,
the operator norm of the modulus defines a lattice norm on order-bounded
operators. It is the minimum operator norm among operators dominating the modulus,
is submultiplicative under composition, and is complete when the codomain is complete.
-/

open Filter
open scoped Topology

namespace OrderBoundedHom

variable {E F : Type*}

section Continuous

variable [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [BanachLattice E]
  [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [NormedVectorLattice F]

/-- The linear map sending an order-bounded operator to its underlying
continuous linear map. -/
noncomputable def toContinuousLinearMap :
    OrderBoundedHom E F →ₗ[ℝ] (E →L[ℝ] F) where
  toFun T := ⟨T.toLinearMap, T.isOrderBounded'.continuous⟩
  map_add' _ _ := ContinuousLinearMap.ext (fun _ ↦ rfl)
  map_smul' _ _ := ContinuousLinearMap.ext (fun _ ↦ rfl)

/-- Passing to the continuous linear map preserves evaluation. -/
@[simp]
theorem toContinuousLinearMap_apply (T : OrderBoundedHom E F) (x : E) :
    toContinuousLinearMap T x = T x := by
  rfl

/-- Passing to the continuous linear map is injective. -/
theorem toContinuousLinearMap_injective :
    Function.Injective (toContinuousLinearMap (E := E) (F := F)) := by
  exact fun _ _ h ↦ OrderBoundedHom.ext (fun x ↦ DFunLike.congr_fun h x)

/-- If `|T x| ≤ S |x|` for every `x`, then the operator norm of `T` is at most that of `S`. -/
private lemma opNorm_le_of_abs_le (T S : E →L[ℝ] F)
    (h : ∀ x, |T x| ≤ S |x|) : ‖T‖ ≤ ‖S‖ := by
  exact ContinuousLinearMap.opNorm_le_bound T (norm_nonneg S) (fun x ↦
    (norm_le_norm_of_abs_le_abs ((h x).trans (le_abs_self _))).trans
      ((S.le_opNorm |x|).trans_eq (congrArg (‖S‖ * ·) (norm_abs_eq_norm x))))

end Continuous

section RegularNorm

variable [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [BanachLattice E]
  [NormedAddCommGroup F] [ConditionallyCompleteLattice F]
  [IsOrderedAddMonoid F] [NormedVectorLattice F]

/-- The operator norm is monotone on positive order-bounded operators. -/
private lemma opNorm_mono {T S : OrderBoundedHom E F} (hT : 0 ≤ T) (hTS : T ≤ S) :
    ‖toContinuousLinearMap T‖ ≤ ‖toContinuousLinearMap S‖ := by
  exact opNorm_le_of_abs_le _ _ (fun x ↦
    (Positive.abs_le_map_abs (show Positive T.toLinearMap from le_iff.mp hT) x).trans
      (le_iff.mp hTS |x| (abs_nonneg x)))

/-- The regular norm of an order-bounded operator is the operator norm of its modulus. -/
private noncomputable instance regularNorm : Norm (OrderBoundedHom E F) where
  norm T := ‖toContinuousLinearMap |T|‖

/-- The regular norm satisfies the norm axioms and is homogeneous under real scalar
multiplication. -/
private lemma regular_norm_core : NormedSpace.Core ℝ (OrderBoundedHom E F) where
  norm_nonneg T := norm_nonneg (toContinuousLinearMap |T|)
  norm_smul c T := by
    change ‖toContinuousLinearMap |c • T|‖ = ‖c‖ * ‖toContinuousLinearMap |T|‖
    simp only [abs_smul', map_smul, norm_smul, Real.norm_eq_abs, abs_abs]
  norm_triangle T S :=
    (opNorm_mono (abs_nonneg (T + S)) (abs_add_le T S)).trans
      (norm_add_le (toContinuousLinearMap |T|) (toContinuousLinearMap |S|))
  norm_eq_zero_iff T :=
    ⟨fun h ↦ (abs_eq_zero_iff_zero T).mp (toContinuousLinearMap_injective
      ((norm_eq_zero.mp h).trans (map_zero toContinuousLinearMap).symm)),
      fun h ↦ h ▸ (show ‖toContinuousLinearMap |(0 : OrderBoundedHom E F)|‖ = 0 by
        simp only [abs_zero, map_zero, norm_zero])⟩

/-- The regular operator norm defines a normed additive group. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (OrderBoundedHom E F) :=
  NormedAddCommGroup.ofCore regular_norm_core

/-- The regular norm is the operator norm of the modulus. -/
theorem norm_def (T : OrderBoundedHom E F) :
    ‖T‖ = ‖toContinuousLinearMap |T|‖ := by
  rfl

/-- The regular norm is the minimum operator norm among operators dominating the modulus. -/
theorem isLeast_opNorm (T : OrderBoundedHom E F) :
    IsLeast {r : ℝ | ∃ S : OrderBoundedHom E F, |T| ≤ S ∧
      ‖toContinuousLinearMap S‖ = r} ‖T‖ := by
  exact ⟨⟨|T|, le_rfl, (norm_def T).symm⟩,
    fun _ ⟨S, hS, hr⟩ ↦ (opNorm_mono (abs_nonneg T) hS).trans_eq hr⟩

/-- The regular norm is the infimum of the operator norms of operators dominating its modulus. -/
theorem norm_eq_sInf (T : OrderBoundedHom E F) :
    ‖T‖ = sInf {r : ℝ | ∃ S : OrderBoundedHom E F, |T| ≤ S ∧
      ‖toContinuousLinearMap S‖ = r} :=
  (isLeast_opNorm T).csInf_eq.symm

/-- The regular operator norm is a lattice norm. -/
noncomputable instance instNormedVectorLattice :
    NormedVectorLattice (OrderBoundedHom E F) where
  solid {_ _} h := opNorm_mono (abs_nonneg _) h
  norm_smul := regular_norm_core.norm_smul

/-- The operator norm is bounded by the regular norm. -/
theorem norm_toContinuousLinearMap_le (T : OrderBoundedHom E F) :
    ‖toContinuousLinearMap T‖ ≤ ‖T‖ := by
  exact opNorm_le_of_abs_le _ _ (fun x ↦
    (isLUB_abs_apply (f := T) (abs_nonneg x)).1 ⟨x, le_rfl, rfl⟩)

/-- For positive operators, the regular and operator norms coincide. -/
theorem norm_eq_opNorm_of_nonneg {T : OrderBoundedHom E F} (hT : 0 ≤ T) :
    ‖T‖ = ‖toContinuousLinearMap T‖ := by
  rw [norm_def, abs_of_nonneg hT]

/-- The regular norm bounds the norm of every operator value. -/
theorem norm_apply_le (T : OrderBoundedHom E F) (x : E) :
    ‖T x‖ ≤ ‖T‖ * ‖x‖ := by
  exact ((toContinuousLinearMap T).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_toContinuousLinearMap_le T) (norm_nonneg x))

section Completeness

/-- Passing from the regular norm to the operator norm is a Lipschitz map with constant one. -/
private lemma lipschitz_toContinuousLinearMap :
    LipschitzWith 1 (toContinuousLinearMap (E := E) (F := F)) := by
  exact AddMonoidHomClass.lipschitz_of_bound_nnnorm _ 1 (fun T ↦
    (norm_toContinuousLinearMap_le T).trans_eq (one_mul ‖T‖).symm)

/-- An operator-norm limit of moduli of order-bounded operators is positive. -/
private lemma positive_modulus_limit (u : ℕ → OrderBoundedHom E F) (S : E →L[ℝ] F)
    (hS : Tendsto (fun n ↦ toContinuousLinearMap |u n|) atTop (𝓝 S)) :
    Positive S.toLinearMap := by
  intro x hx
  exact ge_of_tendsto'
    (((ContinuousLinearMap.apply ℝ F x).continuous.tendsto S).comp hS)
    (fun n ↦ le_iff.mp (abs_nonneg (u n)) x hx)

/-- If operators converge to `T` and their moduli converge to `S` in operator norm, then `|T x| ≤
S |x|` for every `x`. -/
private lemma modulus_dominates_limit (u : ℕ → OrderBoundedHom E F)
    (T S : E →L[ℝ] F)
    (hT : Tendsto (fun n ↦ toContinuousLinearMap (u n)) atTop (𝓝 T))
    (hS : Tendsto (fun n ↦ toContinuousLinearMap |u n|) atTop (𝓝 S)) :
    ∀ x, |T x| ≤ S |x| := by
  intro x
  exact le_of_tendsto_of_tendsto'
    (NormedVectorLattice.lipschitzWith_abs.continuous.continuousAt.tendsto.comp
      (((ContinuousLinearMap.apply ℝ F x).continuous.tendsto T).comp hT))
    (((ContinuousLinearMap.apply ℝ F |x|).continuous.tendsto S).comp hS)
    (fun n ↦ (isLUB_abs_apply (f := u n) (abs_nonneg x)).1 ⟨x, le_rfl, rfl⟩)

/-- A continuous linear map dominated in absolute value by a positive operator is order bounded.
-/
private lemma orderBounded_of_domination (T S : E →L[ℝ] F)
    (hS : Positive S.toLinearMap) (hdom : ∀ x, |T x| ≤ S |x|) :
    IsOrderBounded T.toLinearMap := by
  exact fun x hx ↦ ⟨S x, hS x hx, fun z hz ↦
    (hdom z).trans ((Positive.monotone_iff.mpr hS) hz)⟩

/-- If `|T x| ≤ S |x|` for every `x` and `S` is positive, then the regular norm of `T` is at most
the operator norm of `S`. -/
private lemma norm_le_of_domination (T : OrderBoundedHom E F) (S : E →L[ℝ] F)
    (hS : Positive S.toLinearMap) (hdom : ∀ x, |T x| ≤ S |x|) :
    ‖T‖ ≤ ‖S‖ := by
  have hmod (y : E) (hy : 0 ≤ y) : |T| y ≤ S y := by
    refine (isLUB_abs_apply (f := T) hy).2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hdom z).trans ((Positive.monotone_iff.mpr hS) hz)
  exact opNorm_le_of_abs_le _ _ (fun x ↦
    (Positive.abs_le_map_abs (show Positive (|T|).toLinearMap from
      le_iff.mp (abs_nonneg T)) x).trans (hmod |x| (abs_nonneg x)))

variable [CompleteSpace F]

/-- A sequence that is Cauchy in the regular norm has a limit in operator norm when the codomain
is complete. -/
private lemma exists_opNorm_limit (u : ℕ → OrderBoundedHom E F) (hu : CauchySeq u) :
    ∃ T : E →L[ℝ] F, Tendsto (fun n ↦ toContinuousLinearMap (u n)) atTop (𝓝 T) := by
  exact cauchySeq_tendsto_of_complete
    (lipschitz_toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)

/-- A sequence that is Cauchy in the regular norm converges in operator norm to an order-bounded
operator when the codomain is complete. -/
private lemma exists_regular_opNorm_limit (u : ℕ → OrderBoundedHom E F)
    (hu : CauchySeq u) :
    ∃ T : OrderBoundedHom E F,
      Tendsto (fun n ↦ toContinuousLinearMap (u n)) atTop (𝓝 (toContinuousLinearMap T)) := by
  obtain ⟨T, hT⟩ := exists_opNorm_limit u hu
  obtain ⟨S, hS⟩ := exists_opNorm_limit (fun n ↦ |u n|)
    (NormedVectorLattice.lipschitzWith_abs.uniformContinuous.comp_cauchySeq hu)
  exact ⟨⟨T.toLinearMap, orderBounded_of_domination T S (positive_modulus_limit u S hS)
    (modulus_dominates_limit u T S hT hS)⟩, hT⟩

/-- For a sequence that is Cauchy in the regular norm, an eventual bound on its regular norms also
bounds the regular norm of its operator-norm limit. -/
private lemma norm_le_of_cauchy_opNorm_limit_bound (u : ℕ → OrderBoundedHom E F)
    (hu : CauchySeq u) (T : OrderBoundedHom E F)
    (hT : Tendsto (fun n ↦ toContinuousLinearMap (u n)) atTop (𝓝 (toContinuousLinearMap T)))
    (r : ℝ) (hr : ∀ᶠ n in atTop, ‖u n‖ ≤ r) : ‖T‖ ≤ r := by
  obtain ⟨S, hS⟩ := exists_opNorm_limit (fun n ↦ |u n|)
    (NormedVectorLattice.lipschitzWith_abs.uniformContinuous.comp_cauchySeq hu)
  exact (norm_le_of_domination T S (positive_modulus_limit u S hS)
    (modulus_dominates_limit u (toContinuousLinearMap T) S hT hS)).trans
      (le_of_tendsto hS.norm hr)

/-- A sequence that is Cauchy in the regular norm and converges in operator norm also converges in
the regular norm to the same limit. -/
private lemma regular_tendsto_of_cauchy_opNorm_limit (u : ℕ → OrderBoundedHom E F)
    (hu : CauchySeq u) (T : OrderBoundedHom E F)
    (hT : Tendsto (fun n ↦ toContinuousLinearMap (u n)) atTop (𝓝 (toContinuousLinearMap T))) :
    Tendsto u atTop (𝓝 T) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbound : ‖T - u n‖ ≤ ε / 2 := by
    apply norm_le_of_cauchy_opNorm_limit_bound (fun m ↦ u m - u n)
    · simpa only [sub_eq_add_neg] using
        (hu.add_const : CauchySeq (fun m ↦ u m + -u n))
    · simpa only [map_sub] using hT.sub_const (toContinuousLinearMap (u n))
    · exact eventually_atTop.mpr ⟨N, fun m hm ↦
        (by simpa only [dist_eq_norm] using (hN m hm n hn).le)⟩
  simpa only [dist_eq_norm, norm_sub_rev] using hbound.trans_lt (half_lt_self hε)

/-- Every sequence that is Cauchy in the regular norm converges in that norm when the codomain is
complete. -/
private lemma cauchySeq_has_limit (u : ℕ → OrderBoundedHom E F) (hu : CauchySeq u) :
    ∃ T, Tendsto u atTop (𝓝 T) := by
  obtain ⟨T, hT⟩ := exists_regular_opNorm_limit u hu
  exact ⟨T, regular_tendsto_of_cauchy_opNorm_limit u hu T hT⟩

/-- The regular operator norm is complete when the codomain is complete. -/
noncomputable instance instCompleteSpace :
    CompleteSpace (OrderBoundedHom E F) :=
  Metric.complete_of_cauchySeq_tendsto cauchySeq_has_limit

/-- Order-bounded operators form a Banach lattice under the regular norm. -/
noncomputable instance instBanachLattice :
    BanachLattice (OrderBoundedHom E F) where

end Completeness
end RegularNorm

section Composition

variable {G : Type*}
  [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [BanachLattice E]
  [NormedAddCommGroup F] [ConditionallyCompleteLattice F]
  [IsOrderedAddMonoid F] [BanachLattice F]
  [NormedAddCommGroup G] [ConditionallyCompleteLattice G]
  [IsOrderedAddMonoid G] [NormedVectorLattice G]

/-- The regular norm of a composition is at most the product of the regular norms. -/
theorem norm_comp_le (S : OrderBoundedHom F G) (T : OrderBoundedHom E F) :
    ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := by
  exact (norm_le_of_domination (S.comp T)
    ((toContinuousLinearMap |S|).comp (toContinuousLinearMap |T|))
    (fun x hx ↦ le_iff.mp (abs_nonneg S) _ (le_iff.mp (abs_nonneg T) x hx))
    (fun x ↦ ((isLUB_abs_apply (f := S) (abs_nonneg (T x))).1
      ⟨T x, le_rfl, rfl⟩).trans
        ((Positive.monotone_iff.mpr (show Positive (|S|).toLinearMap from
          le_iff.mp (abs_nonneg S)))
          ((isLUB_abs_apply (f := T) (abs_nonneg x)).1 ⟨x, le_rfl, rfl⟩)))).trans
    (ContinuousLinearMap.opNorm_comp_le _ _)

end Composition

end OrderBoundedHom
