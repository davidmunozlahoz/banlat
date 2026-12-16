/-
Authors: Gonzalo Martínez-Fernández
-/

import BanLat.Operators.RegularContinuous
import BanLat.Operators.RieszKantorovich
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Regular norm

Continuous regular operators between normed vector lattices carry the regular norm, defined
as the infimum of the operator norms of their continuous positive majorants. This norm is
submultiplicative under composition and complete whenever the codomain is complete.
For a Banach lattice domain and a Dedekind complete codomain, it induces a lattice norm on
order-bounded operators, equal to the operator norm of the modulus.
-/

open Filter
open scoped Topology

namespace RegularContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [NormedVectorLattice E] [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [NormedVectorLattice F]

/-- Operator norms of continuous majorants of the absolute values of an operator. -/
private def majorantNorms (T : RegularContinuousLinearMap E F) : Set ℝ :=
  {r | ∃ S : E →L[ℝ] F, (∀ x, |T x| ≤ S |x|) ∧ ‖S‖ = r}

/-- Every continuous regular operator has a continuous majorant. -/
private lemma majorantNorms_nonempty (T : RegularContinuousLinearMap E F) :
    (majorantNorms T).Nonempty :=
  (T.exists_dominating).elim (fun S hS ↦ ⟨‖S‖, S, hS, rfl⟩)

/-- Operator norms of majorants are bounded below by zero. -/
private lemma majorantNorms_bddBelow (T : RegularContinuousLinearMap E F) :
    BddBelow (majorantNorms T) :=
  ⟨0, fun _ ⟨S, _, hS⟩ ↦ hS ▸ norm_nonneg S⟩

/-- The infimum used to construct the regular norm. -/
private noncomputable def normAux (T : RegularContinuousLinearMap E F) : ℝ :=
  sInf (majorantNorms T)

/-- Each continuous majorant bounds the defining infimum. -/
private lemma normAux_le (T : RegularContinuousLinearMap E F) (S : E →L[ℝ] F)
    (h : ∀ x, |T x| ≤ S |x|) : normAux T ≤ ‖S‖ :=
  csInf_le (majorantNorms_bddBelow T) ⟨S, h, rfl⟩

/-- Domination of absolute values implies domination of operator norms. -/
private lemma opNorm_le_of_domination (T S : E →L[ℝ] F)
    (h : ∀ x, |T x| ≤ S |x|) : ‖T‖ ≤ ‖S‖ :=
  ContinuousLinearMap.opNorm_le_bound T (norm_nonneg S) (fun x ↦
    (norm_le_norm_of_abs_le_abs ((h x).trans (le_abs_self _))).trans
      ((S.le_opNorm |x|).trans_eq (congrArg (‖S‖ * ·) (norm_abs_eq_norm x))))

/-- The defining infimum dominates the usual operator norm. -/
private lemma opNorm_le_normAux (T : RegularContinuousLinearMap E F) :
    ‖toContinuousLinearMap T‖ ≤ normAux T :=
  le_csInf (majorantNorms_nonempty T)
    (fun _ ⟨S, hS, hr⟩ ↦ (opNorm_le_of_domination _ S hS).trans_eq hr)

/-- The defining infimum is nonnegative. -/
private lemma normAux_nonneg (T : RegularContinuousLinearMap E F) : 0 ≤ normAux T :=
  (norm_nonneg (toContinuousLinearMap T)).trans (opNorm_le_normAux T)

/-- The defining infimum vanishes at the zero operator. -/
private lemma normAux_zero : normAux (0 : RegularContinuousLinearMap E F) = 0 :=
  le_antisymm
    ((normAux_le 0 0 (fun _ ↦ show |(0 : F)| ≤ 0 from (abs_zero).le)).trans_eq norm_zero)
    (normAux_nonneg 0)

/-- Continuous majorants approximate the defining infimum from above. -/
private lemma exists_dominating_lt (T : RegularContinuousLinearMap E F) {ε : ℝ}
    (hε : 0 < ε) : ∃ S : E →L[ℝ] F, (∀ x, |T x| ≤ S |x|) ∧ ‖S‖ < normAux T + ε := by
  obtain ⟨r, ⟨S, hS, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (majorantNorms_nonempty T)
    (lt_add_of_pos_right (normAux T) hε)
  exact ⟨S, hS, hr⟩

/-- Sums of majorants give the triangle inequality for the defining infimum. -/
private lemma normAux_add_le (T U : RegularContinuousLinearMap E F) :
    normAux (T + U) ≤ normAux T + normAux U := by
  refine le_of_forall_pos_le_add (fun ε hε ↦ ?_)
  obtain ⟨S, hS, hSn⟩ := exists_dominating_lt T (half_pos hε)
  obtain ⟨R, hR, hRn⟩ := exists_dominating_lt U (half_pos hε)
  exact (normAux_le (T + U) (S + R)
    (fun x ↦ (abs_add_le (T x) (U x)).trans (add_le_add (hS x) (hR x)))).trans
      ((norm_add_le S R).trans (by linarith))

/-- Scaling majorants bounds the defining infimum of a scalar multiple. -/
private lemma normAux_smul_le (c : ℝ) (T : RegularContinuousLinearMap E F) :
    normAux (c • T) ≤ ‖c‖ * normAux T := by
  by_cases hc : c = 0
  · simp only [hc, zero_smul, normAux_zero, norm_zero, zero_mul, le_refl]
  · have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [mul_comm, ← div_le_iff₀ hc']
    refine le_csInf (majorantNorms_nonempty T) ?_
    rintro _ ⟨S, hS, rfl⟩
    apply (div_le_iff₀ hc').mpr
    exact (normAux_le (c • T) (|c| • S) (fun x ↦ by
      change |c • T x| ≤ |c| • S |x|
      rw [abs_smul']
      exact smul_le_smul_of_nonneg_left (hS x) (abs_nonneg c))).trans_eq
        (by simp only [norm_smul, Real.norm_eq_abs, abs_abs, mul_comm])

/-- The defining infimum is a real seminorm. -/
private noncomputable def regularSeminorm : Seminorm ℝ (RegularContinuousLinearMap E F) :=
  Seminorm.ofSMulLE normAux normAux_zero normAux_add_le normAux_smul_le

/-- The provisional norm is the infimum of majorant norms. -/
private noncomputable instance : Norm (RegularContinuousLinearMap E F) :=
  ⟨normAux⟩

/-- Domination of the operator norm makes the regular seminorm a norm. -/
private lemma regular_norm_core : NormedSpace.Core ℝ (RegularContinuousLinearMap E F) where
  norm_nonneg := normAux_nonneg
  norm_smul := regularSeminorm.smul'
  norm_triangle := normAux_add_le
  norm_eq_zero_iff T := ⟨fun h ↦ toContinuousLinearMap_injective
    ((norm_eq_zero.mp (le_antisymm ((opNorm_le_normAux T).trans_eq h) (norm_nonneg _))).trans
      (map_zero toContinuousLinearMap).symm), fun h ↦ h ▸ normAux_zero⟩

/-- The regular norm makes continuous regular operators a normed additive group. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (RegularContinuousLinearMap E F) :=
  NormedAddCommGroup.ofCore regular_norm_core

/-- Continuous regular operators form a real normed space under the regular norm. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (RegularContinuousLinearMap E F) where
  norm_smul_le := normAux_smul_le

/-- The regular norm is the infimum of the operator norms of continuous majorants. -/
theorem norm_def (T : RegularContinuousLinearMap E F) :
    ‖T‖ = sInf {r : ℝ | ∃ S : E →L[ℝ] F, (∀ x, |T x| ≤ S |x|) ∧ ‖S‖ = r} :=
  rfl

/-- A continuous majorant bounds the regular norm. -/
theorem norm_le_of_domination (T : RegularContinuousLinearMap E F) (S : E →L[ℝ] F)
    (h : ∀ x, |T x| ≤ S |x|) : ‖T‖ ≤ ‖S‖ :=
  normAux_le T S h

/-- The usual operator norm is at most the regular norm. -/
theorem norm_toContinuousLinearMap_le (T : RegularContinuousLinearMap E F) :
    ‖toContinuousLinearMap T‖ ≤ ‖T‖ :=
  opNorm_le_normAux T

/-- A continuous positive majorant can be chosen arbitrarily close to the regular norm. -/
theorem exists_dominating_norm_lt (T : RegularContinuousLinearMap E F) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : E →L[ℝ] F, (∀ x, |T x| ≤ S |x|) ∧ ‖S‖ < ‖T‖ + ε :=
  exists_dominating_lt T hε

/-- For positive operators the regular norm agrees with the usual operator norm. -/
theorem norm_eq_opNorm_of_positive (T : RegularContinuousLinearMap E F)
    (h : Positive (toContinuousLinearMap T).toLinearMap) :
    ‖T‖ = ‖toContinuousLinearMap T‖ :=
  le_antisymm (norm_le_of_domination T _ h.abs_le_map_abs) (norm_toContinuousLinearMap_le T)

/-- The regular norm bounds the norm of every operator value. -/
theorem norm_apply_le (T : RegularContinuousLinearMap E F) (x : E) :
    ‖T x‖ ≤ ‖T‖ * ‖x‖ :=
  ((toContinuousLinearMap T).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_toContinuousLinearMap_le T) (norm_nonneg x))

/-- Finite sums preserve domination of absolute values. -/
private lemma domination_sum {ι : Type*} (u v : ι → E →L[ℝ] F)
    (h : ∀ i x, |u i x| ≤ v i |x|) (s : Finset ι) (x : E) :
    |(∑ i ∈ s, u i) x| ≤ (∑ i ∈ s, v i) |x| := by
  simpa only [sum_apply] using
    (Finset.le_sum_of_subadditive abs abs_zero.le abs_add_le s (fun i ↦ u i x)).trans
      (Finset.sum_le_sum (fun i _ ↦ h i x))

/-- Limits in operator norm preserve domination of absolute values. -/
private lemma domination_limit (u v : ℕ → E →L[ℝ] F) (T S : E →L[ℝ] F)
    (hT : Tendsto u atTop (𝓝 T)) (hS : Tendsto v atTop (𝓝 S))
    (h : ∀ n x, |u n x| ≤ v n |x|) : ∀ x, |T x| ≤ S |x| :=
  fun x ↦ le_of_tendsto_of_tendsto'
    (NormedVectorLattice.lipschitzWith_abs.continuous.continuousAt.tendsto.comp
      (((ContinuousLinearMap.apply ℝ F x).continuous.tendsto T).comp hT))
    (((ContinuousLinearMap.apply ℝ F |x|).continuous.tendsto S).comp hS)
    (fun n ↦ h n x)

/-- Sums of convergent operator series preserve domination of absolute values. -/
private lemma domination_hasSum (u v : ℕ → E →L[ℝ] F) (T S : E →L[ℝ] F)
    (hT : HasSum u T) (hS : HasSum v S) (h : ∀ n x, |u n x| ≤ v n |x|) :
    ∀ x, |T x| ≤ S |x| :=
  domination_limit _ _ T S hT.tendsto_sum_nat hS.tendsto_sum_nat
    (fun n x ↦ domination_sum u v h (Finset.range n) x)

/-- An absolutely summable regular series has absolutely summable continuous majorants. -/
private lemma exists_summable_dominating (u : ℕ → RegularContinuousLinearMap E F)
    (hu : Summable (fun n ↦ ‖u n‖)) :
    ∃ v : ℕ → E →L[ℝ] F, (∀ n x, |u n x| ≤ v n |x|) ∧
      Summable (fun n ↦ ‖v n‖) := by
  choose v hv hn using fun n ↦ exists_dominating_norm_lt (u n)
    (show 0 < (1 / 2 : ℝ) ^ n from pow_pos (by norm_num) n)
  exact ⟨v, hv, Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (v n))
    (fun n ↦ (hn n).le) (hu.add summable_geometric_two)⟩

/-- The tail of a majorant series bounds the regular norm of the corresponding tail. -/
private lemma norm_sub_sum_le (u : ℕ → RegularContinuousLinearMap E F)
    (v : ℕ → E →L[ℝ] F) (T : RegularContinuousLinearMap E F) (S : E →L[ℝ] F)
    (hT : HasSum (fun n ↦ toContinuousLinearMap (u n)) (toContinuousLinearMap T))
    (hS : HasSum v S) (h : ∀ n x, |u n x| ≤ v n |x|) (n : ℕ) :
    ‖T - ∑ i ∈ Finset.range n, u i‖ ≤ ‖S - ∑ i ∈ Finset.range n, v i‖ := by
  apply norm_le_of_domination
  intro x
  change |toContinuousLinearMap (T - ∑ i ∈ Finset.range n, u i) x| ≤ _
  rw [map_sub, map_sum]
  exact domination_hasSum (fun i ↦ toContinuousLinearMap (u (i + n)))
    (fun i ↦ v (i + n)) _ _ ((hasSum_nat_add_iff' n).mpr hT)
    ((hasSum_nat_add_iff' n).mpr hS) (fun i ↦ h (i + n)) x

/-- A convergent majorant series gives convergence in the regular norm. -/
private lemma tendsto_sum_of_dominating (u : ℕ → RegularContinuousLinearMap E F)
    (v : ℕ → E →L[ℝ] F) (T : RegularContinuousLinearMap E F) (S : E →L[ℝ] F)
    (hT : HasSum (fun n ↦ toContinuousLinearMap (u n)) (toContinuousLinearMap T))
    (hS : HasSum v S) (h : ∀ n x, |u n x| ≤ v n |x|) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, u i) atTop (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun n ↦ norm_nonneg _)
    (fun n ↦ (norm_sub_rev _ _).trans_le (norm_sub_sum_le u v T S hT hS h n))
  simpa only [sub_self, norm_zero] using (hS.tendsto_sum_nat.const_sub S).norm

/-- Absolutely summable regular series converge when the codomain is complete. -/
private lemma summable_has_limit [CompleteSpace F]
    (u : ℕ → RegularContinuousLinearMap E F) (hu : Summable (fun n ↦ ‖u n‖)) :
    ∃ T, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, u i) atTop (𝓝 T) := by
  obtain ⟨v, hv, hvn⟩ := exists_summable_dominating u hu
  have hT := (hu.of_norm_bounded (fun n ↦ norm_toContinuousLinearMap_le (u n))).hasSum
  have hS := hvn.of_norm.hasSum
  let T := ofDomination _ _ (domination_hasSum _ _ _ _ hT hS hv)
  exact ⟨T, tendsto_sum_of_dominating u v T _ hT hS hv⟩

/-- The regular norm is complete whenever the codomain is complete. -/
noncomputable instance instCompleteSpace [CompleteSpace F] :
    CompleteSpace (RegularContinuousLinearMap E F) :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto summable_has_limit

/-- A uniform lower bound for scaled majorant norms passes to the regular norm. -/
private lemma le_mul_norm_of_dominating (T : RegularContinuousLinearMap E F)
    {r c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S : E →L[ℝ] F, (∀ x, |T x| ≤ S |x|) → r ≤ c * ‖S‖) :
    r ≤ c * ‖T‖ := by
  obtain rfl | hc := hc.eq_or_lt
  · obtain ⟨S, hS⟩ := T.exists_dominating
    simpa only [zero_mul] using h S hS
  · rw [mul_comm, ← div_le_iff₀ hc]
    exact le_csInf (majorantNorms_nonempty T) (fun _ ⟨S, hS, hr⟩ ↦
      (div_le_iff₀ hc).mpr (by simpa only [← hr, mul_comm] using h S hS))

variable {G : Type*} [NormedAddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
  [NormedVectorLattice G]

/-- The regular norm is submultiplicative under composition. -/
theorem norm_comp_le (S : RegularContinuousLinearMap F G)
    (T : RegularContinuousLinearMap E F) : ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := by
  apply le_mul_norm_of_dominating T (norm_nonneg S)
  intro B hB
  rw [mul_comm]
  apply le_mul_norm_of_dominating S (norm_nonneg B)
  intro A hA
  exact (norm_le_of_domination (S.comp T) (A.comp B)
    (domination_comp _ A _ B hA hB)).trans
      ((ContinuousLinearMap.opNorm_comp_le A B).trans_eq (mul_comm _ _))

end RegularContinuousLinearMap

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

end Continuous

section RegularNorm

variable [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [BanachLattice E]
  [NormedAddCommGroup F] [ConditionallyCompleteLattice F]
  [IsOrderedAddMonoid F] [NormedVectorLattice F]

/-- The operator norm is monotone on positive order-bounded operators. -/
private lemma opNorm_mono {T S : OrderBoundedHom E F} (hT : 0 ≤ T) (hTS : T ≤ S) :
    ‖toContinuousLinearMap T‖ ≤ ‖toContinuousLinearMap S‖ := by
  exact RegularContinuousLinearMap.opNorm_le_of_domination _ _ (fun x ↦
    (Positive.abs_le_map_abs (show Positive T.toLinearMap from le_iff.mp hT) x).trans
      (le_iff.mp hTS |x| (abs_nonneg x)))

/-- With a Banach domain and Dedekind complete codomain, order-bounded operators
are precisely the continuous regular operators. -/
private noncomputable def regularEquiv :
    OrderBoundedHom E F ≃ₗ[ℝ] RegularContinuousLinearMap E F where
  toFun T := RegularContinuousLinearMap.ofRegular (toContinuousLinearMap T)
    T.isOrderBounded'.isRegularOp
  invFun T := ⟨(RegularContinuousLinearMap.toContinuousLinearMap T).toLinearMap,
    T.isRegularOp.isOrderBounded⟩
  left_inv _ := ext (fun _ ↦ rfl)
  right_inv _ := RegularContinuousLinearMap.ext (fun _ ↦ rfl)
  map_add' _ _ := RegularContinuousLinearMap.ext (fun _ ↦ rfl)
  map_smul' _ _ := RegularContinuousLinearMap.ext (fun _ ↦ rfl)

/-- Every continuous majorant bounds the operator norm of the modulus. -/
private lemma modulus_opNorm_le_of_domination (T : OrderBoundedHom E F) (S : E →L[ℝ] F)
    (hdom : ∀ x, |T x| ≤ S |x|) : ‖toContinuousLinearMap |T|‖ ≤ ‖S‖ := by
  have hS := RegularContinuousLinearMap.positive_of_domination
    (T := toContinuousLinearMap T) (S := S) hdom
  have hmod (y : E) (hy : 0 ≤ y) : |T| y ≤ S y := by
    refine (isLUB_abs_apply (f := T) hy).2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hdom z).trans ((Positive.monotone_iff.mpr hS) hz)
  exact RegularContinuousLinearMap.opNorm_le_of_domination _ _ (fun x ↦
    (Positive.abs_le_map_abs (show Positive (|T|).toLinearMap from
      le_iff.mp (abs_nonneg T)) x).trans (hmod |x| (abs_nonneg x)))

/-- The general regular norm agrees with the operator norm of the modulus. -/
private lemma norm_regularEquiv (T : OrderBoundedHom E F) :
    ‖regularEquiv T‖ = ‖toContinuousLinearMap |T|‖ := by
  refine le_antisymm (RegularContinuousLinearMap.norm_le_of_domination _ _
    (fun x ↦ (isLUB_abs_apply (f := T) (abs_nonneg x)).1 ⟨x, le_rfl, rfl⟩)) ?_
  rw [RegularContinuousLinearMap.norm_def]
  refine le_csInf ?_ ?_
  · obtain ⟨S, hS⟩ := (regularEquiv T).exists_dominating
    exact ⟨‖S‖, S, hS, rfl⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact modulus_opNorm_le_of_domination T S hS

/-- The regular norm on order-bounded operators is induced by continuous regular operators. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (OrderBoundedHom E F) :=
  NormedAddCommGroup.induced _ _ regularEquiv regularEquiv.injective

/-- The induced regular norm is compatible with real scalar multiplication. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (OrderBoundedHom E F) :=
  NormedSpace.induced ℝ _ _ regularEquiv

/-- The regular norm is the operator norm of the modulus. -/
theorem norm_def (T : OrderBoundedHom E F) :
    ‖T‖ = ‖toContinuousLinearMap |T|‖ :=
  norm_regularEquiv T

/-- For a Banach lattice domain and a Dedekind complete codomain, order-bounded operators
are linearly isometric to continuous regular operators. -/
noncomputable def continuousRegularIsometryEquiv :
    OrderBoundedHom E F ≃ₗᵢ[ℝ] RegularContinuousLinearMap E F where
  toLinearEquiv := regularEquiv
  norm_map' _ := rfl

/-- The regular norm is the minimum operator norm among operators dominating the modulus. -/
theorem isLeast_opNorm (T : OrderBoundedHom E F) :
    IsLeast {r : ℝ | ∃ S : OrderBoundedHom E F, |T| ≤ S ∧
      ‖toContinuousLinearMap S‖ = r} ‖T‖ := by
  exact ⟨⟨|T|, le_rfl, (norm_def T).symm⟩,
    fun _ ⟨S, hS, hr⟩ ↦ (norm_def T).trans_le
      ((opNorm_mono (abs_nonneg T) hS).trans_eq hr)⟩

/-- The regular norm is the infimum of the operator norms of operators dominating its modulus. -/
theorem norm_eq_sInf (T : OrderBoundedHom E F) :
    ‖T‖ = sInf {r : ℝ | ∃ S : OrderBoundedHom E F, |T| ≤ S ∧
      ‖toContinuousLinearMap S‖ = r} :=
  (isLeast_opNorm T).csInf_eq.symm

/-- The regular operator norm is a lattice norm. -/
noncomputable instance instNormedVectorLattice :
    NormedVectorLattice (OrderBoundedHom E F) where
  solid {T S} h := (norm_def T).trans_le
    ((opNorm_mono (abs_nonneg T) h).trans_eq (norm_def S).symm)
  norm_smul := norm_smul

/-- The operator norm is bounded by the regular norm. -/
theorem norm_toContinuousLinearMap_le (T : OrderBoundedHom E F) :
    ‖toContinuousLinearMap T‖ ≤ ‖T‖ :=
  RegularContinuousLinearMap.norm_toContinuousLinearMap_le (regularEquiv T)

/-- For positive operators, the regular and operator norms coincide. -/
theorem norm_eq_opNorm_of_nonneg {T : OrderBoundedHom E F} (hT : 0 ≤ T) :
    ‖T‖ = ‖toContinuousLinearMap T‖ := by
  rw [norm_def, abs_of_nonneg hT]

/-- The regular norm bounds the norm of every operator value. -/
theorem norm_apply_le (T : OrderBoundedHom E F) (x : E) :
    ‖T x‖ ≤ ‖T‖ * ‖x‖ :=
  RegularContinuousLinearMap.norm_apply_le (regularEquiv T) x

/-- The regular operator norm is complete when the codomain is complete. -/
noncomputable instance instCompleteSpace [CompleteSpace F] :
    CompleteSpace (OrderBoundedHom E F) :=
  continuousRegularIsometryEquiv.toIsometryEquiv.completeSpace

/-- Order-bounded operators form a Banach lattice under the regular norm. -/
noncomputable instance instBanachLattice [CompleteSpace F] :
    BanachLattice (OrderBoundedHom E F) where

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
    ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ :=
  RegularContinuousLinearMap.norm_comp_le (regularEquiv S) (regularEquiv T)

end Composition

end OrderBoundedHom
