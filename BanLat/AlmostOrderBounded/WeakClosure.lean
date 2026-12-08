/-
Authors: Raúl Enrique Pariente-Martín
-/

import BanLat.AlmostOrderBounded
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Almost order boundedness of weak closures

Let `F` be an almost order bounded subset of a normed vector lattice.
The theorem `AlmostOrderBounded.weakClosure` shows that the closure of `F`
in the weak topology is also almost order bounded.
-/

open Set

/-- The weak closure of an almost order bounded set in a normed vector lattice
is almost order bounded. -/
theorem AlmostOrderBounded.weakClosure {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [NormedVectorLattice E] {F : Set E} (hF : AlmostOrderBounded F) :
    AlmostOrderBounded (toWeakSpace ℝ E ⁻¹' closure (toWeakSpace ℝ E '' F)) := by
  have hconv : AlmostOrderBounded (convexHull ℝ F) := by
    apply almostOrderBounded_iff_subset_add_closedBall.mpr
    intro ε hε
    obtain ⟨u, hu, hsub⟩ := almostOrderBounded_iff_subset_add_closedBall.mp hF ε hε
    exact ⟨u, hu, convexHull_min hsub ((convex_Icc _ _).add (convex_closedBall _ _))⟩
  intro ε hε
  obtain ⟨u, hu, htail⟩ := hconv ε hε
  refine ⟨u, hu, fun x hx ↦ ?_⟩
  have hmem : toWeakSpace ℝ E x ∈ closure (toWeakSpace ℝ E '' convexHull ℝ F) :=
    closure_mono (image_mono (subset_convexHull ℝ F)) hx
  rw [← (convex_convexHull ℝ F).toWeakSpace_closure ℝ] at hmem
  obtain ⟨y, hy, heq⟩ := hmem
  have hxy : y = x := (toWeakSpace ℝ E).injective heq
  subst x
  have hc : Continuous (fun z : E ↦ |z| - u) :=
    (continuous_id.sup continuous_id.neg).sub (continuous_const (y := u))
  exact closure_minimal (t := {z : E | ‖(|z| - u)⁺‖ ≤ ε}) (fun z hz ↦ htail z hz)
    (isClosed_le (continuous_norm.comp (continuous_posPart.comp hc)) continuous_const) hy
