/-
Authors: Pedro Tradacete
-/

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Metric quotient maps

Continuous linear maps between normed spaces can be viewed as bounded additive homomorphisms.
A metric linear quotient is precisely a linear contraction such that every element in the codomain
has a preimage with norm arbitrarily close to its own norm.
-/

noncomputable section

universe u

namespace ContinuousLinearMap

variable {𝕜 : Type} {E F : Type u} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- A continuous linear map, regarded as a bounded additive homomorphism. -/
def toNormedAddGroupHom (q : E →L[𝕜] F) : NormedAddGroupHom E F :=
  q.toLinearMap.toAddMonoidHom.mkNormedAddGroupHom ‖q‖ q.le_opNorm

/-- A continuous linear map, regarded as a bounded additive homomorphism, has the same values as
the linear map. -/
@[simp]
theorem toNormedAddGroupHom_apply (q : E →L[𝕜] F) (x : E) :
    q.toNormedAddGroupHom x = q x := rfl

/-- If `q` is contractive and every vector `y : F` has preimages with norms arbitrarily close to
the norm of `y`, then `‖q x‖` is the infimum of the norms of all preimages of `q x`. -/
private theorem quotient_norm_eq (q : E →L[𝕜] F)
    (hnorm : ∀ x, ‖q x‖ ≤ ‖x‖)
    (hlift : ∀ (y : F) (ε : ℝ), 0 < ε → ∃ x, q x = y ∧ ‖x‖ < ‖y‖ + ε)
    (x : E) : ‖q x‖ = sInf ((fun m ↦ ‖x + m‖) '' q.toNormedAddGroupHom.ker) := by
  apply le_antisymm
  · refine le_csInf ⟨‖x + 0‖, 0, q.toNormedAddGroupHom.ker.zero_mem, rfl⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    simpa [map_add, show q m = 0 from hm] using hnorm (x + m)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy, hyn⟩ := hlift (q x) ε hε
    refine le_trans (csInf_le ⟨0, ?_⟩ ?_) hyn.le
    · rintro _ ⟨m, _, rfl⟩
      exact norm_nonneg _
    · refine ⟨y - x, ?_, by simp⟩
      exact (q.toNormedAddGroupHom.mem_ker _).2 (by simp [hy])

/-- A metric linear quotient is precisely a linear contraction such that every element in the
codomain has a preimage with norm arbitrarily close to its own norm. -/
theorem isQuotient_toNormedAddGroupHom_iff (q : E →L[𝕜] F) :
    NormedAddGroupHom.IsQuotient q.toNormedAddGroupHom ↔
      (∀ x, ‖q x‖ ≤ ‖x‖) ∧
        ∀ (y : F) (ε : ℝ), 0 < ε → ∃ x, q x = y ∧ ‖x‖ < ‖y‖ + ε :=
  ⟨fun h ↦ ⟨h.norm_le, fun y _ hε ↦ h.norm_lift hε y⟩,
    fun ⟨hnorm, hlift⟩ ↦
      ⟨fun y ↦ (hlift y 1 zero_lt_one).imp (fun _ hx ↦ hx.1),
        quotient_norm_eq q hnorm hlift⟩⟩

end ContinuousLinearMap
