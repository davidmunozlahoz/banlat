/-
Authors: Pedro Tradacete
-/

import BanLat.PConvexity.Basic
import BanLat.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# p-convexity of quotient Banach lattices

Passing to a quotient of the target by a closed order ideal preserves every p-convexity
constant of an operator. Quotient Banach lattices inherit every p-convexity constant
of the ambient lattice, so their optimal constants cannot increase.
-/

open scoped ENNReal Topology

noncomputable section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {X : Type*} [NormedAddCommGroup X] [Lattice X]
  [IsOrderedAddMonoid X] [BanachLattice X]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : E →L[ℝ] X}

/-- Composing a p-convex operator with the quotient map by a closed order ideal
preserves its admissible constant. -/
theorem ConvexWith.quotient {C : ℝ} (hC : ConvexWith p C T)
    (J : OrderIdeal X) (hJ : IsClosed (J : Set X)) :
    letI := J.quotientNormedAddCommGroup hJ
    letI := J.quotientBanachLattice hJ
    ConvexWith p C (J.toSubmodule.mkQL.comp T) := by
  let := J.quotientNormedAddCommGroup hJ
  let := J.quotientBanachLattice hJ
  refine ⟨hC.1, fun n x ↦ ?_⟩
  have hmap := latticePSum_map p J.mkQVecLatHom (fun i ↦ T (x i))
  calc
    ‖latticePSum p (fun i ↦ (J.toSubmodule.mkQL.comp T) (x i))‖ =
        ‖J.mkQ (latticePSum p (fun i ↦ T (x i)))‖ := congrArg norm hmap.symm
    _ ≤ ‖latticePSum p (fun i ↦ T (x i))‖ :=
      Submodule.Quotient.norm_mk_le J.toSubmodule _
    _ ≤ C * ‖WithLp.toLp p (fun i ↦ ‖x i‖)‖ := hC.2 n x

/-- Passing to a quotient of the target by a closed order ideal preserves
p-convexity of an operator. -/
theorem IsPConvexOp.quotient (hT : IsPConvexOp p T)
    (J : OrderIdeal X) (hJ : IsClosed (J : Set X)) :
    letI := J.quotientNormedAddCommGroup hJ
    letI := J.quotientBanachLattice hJ
    IsPConvexOp p (J.toSubmodule.mkQL.comp T) :=
  letI := J.quotientNormedAddCommGroup hJ
  letI := J.quotientBanachLattice hJ
  hT.elim fun C hC ↦ ⟨C, hC.quotient J hJ⟩

/-- Passing to a quotient of the target cannot increase an operator's optimal
p-convexity constant. -/
theorem IsPConvexOp.convexityConstant_quotient_le (hT : IsPConvexOp p T)
    (J : OrderIdeal X) (hJ : IsClosed (J : Set X)) :
    letI := J.quotientNormedAddCommGroup hJ
    letI := J.quotientBanachLattice hJ
    convexityConstant p (J.toSubmodule.mkQL.comp T) ≤ convexityConstant p T :=
  letI := J.quotientNormedAddCommGroup hJ
  letI := J.quotientBanachLattice hJ
  (hT.convexityConstant_spec.quotient J hJ).convexityConstant_le

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_latticePSum_le_of_lifts {C δ : ℝ}
    (S : F →L[ℝ] X) (q : E →L[ℝ] F) (hC : ConvexWith p C (S.comp q))
    {n : ℕ} (x : Fin n → F) (y : Fin n → E) (hy : ∀ i, q (y i) = x i)
    (hδ : 0 ≤ δ) (hbound : ∀ i, ‖y i‖ ≤ ‖x i‖ + δ) :
    ‖latticePSum p (fun i ↦ S (x i))‖ ≤
      C * ‖WithLp.toLp p (fun i ↦ ‖x i‖ + δ)‖ := by
  have hsum : ‖WithLp.toLp p (fun i ↦ ‖y i‖)‖ ≤
      ‖WithLp.toLp p (fun i ↦ ‖x i‖ + δ)‖ := by
    apply norm_le_norm_of_abs_le_abs
    change ∀ i, |‖y i‖| ≤ |‖x i‖ + δ|
    simpa only [abs_norm, abs_of_nonneg (add_nonneg (norm_nonneg _) hδ)] using hbound
  have h := (hC.2 n y).trans (mul_le_mul_of_nonneg_left hsum hC.1)
  simpa only [ContinuousLinearMap.comp_apply, hy] using h

private lemma convexWith_of_quotient {C : ℝ}
    (S : F →L[ℝ] X) (q : E →L[ℝ] F) (hC : ConvexWith p C (S.comp q))
    (hlift : ∀ x : F, ∀ δ > 0, ∃ y, q y = x ∧ ‖y‖ < ‖x‖ + δ) :
    ConvexWith p C S := by
  refine ⟨hC.1, fun n x ↦ ?_⟩
  have hcont : Continuous (fun δ : ℝ ↦ C *
      ‖WithLp.toLp p (fun i ↦ ‖x i‖ + δ)‖) :=
    continuous_const.mul (continuous_norm.comp ((PiLp.continuous_toLp p _).comp
      (continuous_pi fun _ ↦ continuous_const.add continuous_id)))
  have hlim := (hcont.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  choose y hy hbound using fun i ↦ hlift (x i) δ hδ
  exact norm_latticePSum_le_of_lifts S q hC x y hy hδ.le (fun i ↦ (hbound i).le)

/-- A quotient by a closed order ideal inherits every p-convexity constant
of the ambient Banach lattice. -/
theorem ConvexWith.id_quotient {C : ℝ}
    (hC : IsPConvexWith p C X)
    (J : OrderIdeal X) (hJ : IsClosed (J : Set X)) :
    letI := J.quotientNormedAddCommGroup hJ
    letI := J.quotientBanachLattice hJ
    IsPConvexWith p C (X ⧸ J.toSubmodule) :=
  letI := J.quotientNormedAddCommGroup hJ
  letI := J.quotientBanachLattice hJ
  convexWith_of_quotient (ContinuousLinearMap.id ℝ (X ⧸ J.toSubmodule))
    J.toSubmodule.mkQL (hC.quotient J hJ)
    (fun x _ hδ ↦ Submodule.Quotient.norm_mk_lt x hδ)

/-- Quotients by closed order ideals of p-convex Banach lattices are p-convex. -/
theorem IsPConvex.quotient (hX : IsPConvex p X)
    (J : OrderIdeal X) (hJ : IsClosed (J : Set X)) :
    letI := J.quotientNormedAddCommGroup hJ
    letI := J.quotientBanachLattice hJ
    IsPConvex p (X ⧸ J.toSubmodule) :=
  letI := J.quotientNormedAddCommGroup hJ
  letI := J.quotientBanachLattice hJ
  hX.elim fun C hC ↦ ⟨C, hC.id_quotient J hJ⟩

/-- Taking a quotient by a closed order ideal cannot increase the optimal
p-convexity constant of a Banach lattice. -/
theorem IsPConvex.convexityConstant_quotient_le (hX : IsPConvex p X)
    (J : OrderIdeal X) (hJ : IsClosed (J : Set X)) :
    letI := J.quotientNormedAddCommGroup hJ
    letI := J.quotientBanachLattice hJ
    pConvexityConstant p (X ⧸ J.toSubmodule) ≤ pConvexityConstant p X :=
  letI := J.quotientNormedAddCommGroup hJ
  letI := J.quotientBanachLattice hJ
  ((IsPConvexOp.convexityConstant_spec hX).id_quotient J hJ).convexityConstant_le
