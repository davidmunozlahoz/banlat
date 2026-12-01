/-
Authors: Pedro Tradacete
-/

import BanLat.Operators.OrderBounded
import BanLat.Substructures.Band.BandProjection.PPP
import BanLat.RieszDec
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Orthomorphisms

An orthomorphism is an order-bounded band-preserving linear operator.
Band-preserving operators commute with band projections, and the converse holds
in spaces with the projection property, including Dedekind complete vector lattices.
Orthomorphisms are closed under the linear operations and composition, so they form
the real subalgebra `orth X` of the endomorphism algebra. In fact, on an Archimedean
vector lattice, they form themselves a vector lattice with the usual operator order;
moreover, lattice operations on `orth X` are computed pointwise on positive vectors.
This is the **Bigard-Keimel-Conrad-Diem theorem**.
-/

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [VectorLattice X]

/-- A linear operator is band-preserving if it maps every band into itself. -/
def IsBandPreserving (T : X →ₗ[ℝ] X) : Prop :=
  ∀ (B : Band X) (x : X), x ∈ B → T x ∈ B

/-- An orthomorphism is an order-bounded band-preserving linear operator. -/
def IsOrthomorphism (T : X →ₗ[ℝ] X) : Prop :=
  IsOrderBounded T ∧ IsBandPreserving T

namespace IsBandPreserving

/-- The identity operator is band-preserving. -/
theorem id : IsBandPreserving (LinearMap.id : X →ₗ[ℝ] X) :=
  fun _ _ hx ↦ hx

/-- The zero operator is band-preserving. -/
theorem zero : IsBandPreserving (0 : X →ₗ[ℝ] X) :=
  fun B _ _ ↦ B.toSubmodule.zero_mem

/-- The sum of band-preserving operators is band-preserving. -/
theorem add {S T : X →ₗ[ℝ] X} (hS : IsBandPreserving S) (hT : IsBandPreserving T) :
    IsBandPreserving (S + T) :=
  fun B x hx ↦ B.toSubmodule.add_mem (hS B x hx) (hT B x hx)

/-- The negation of a band-preserving operator is band-preserving. -/
theorem neg {T : X →ₗ[ℝ] X} (hT : IsBandPreserving T) : IsBandPreserving (-T) :=
  fun B x hx ↦ B.toSubmodule.neg_mem (hT B x hx)

/-- The difference of band-preserving operators is band-preserving. -/
theorem sub {S T : X →ₗ[ℝ] X} (hS : IsBandPreserving S) (hT : IsBandPreserving T) :
    IsBandPreserving (S - T) :=
  fun B x hx ↦ B.toSubmodule.sub_mem (hS B x hx) (hT B x hx)

/-- Every real scalar multiple of a band-preserving operator is band-preserving. -/
theorem smul {T : X →ₗ[ℝ] X} (hT : IsBandPreserving T) (r : ℝ) :
    IsBandPreserving (r • T) :=
  fun B x hx ↦ B.toSubmodule.smul_mem r (hT B x hx)

/-- The composition of band-preserving operators is band-preserving. -/
theorem comp {S T : X →ₗ[ℝ] X} (hS : IsBandPreserving S) (hT : IsBandPreserving T) :
    IsBandPreserving (S ∘ₗ T) :=
  fun B x hx ↦ hS B (T x) (hT B x hx)

/-- If `T` is a band-preserving operator, and `x, y` are disjoint, then `T x` and `y` are
disjoint. -/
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

/-- In an Archimedean vector lattice, an operator is band-preserving if and only if it preserves
disjointness from each fixed vector. -/
theorem isBandPreserving_iff_isVLDisjoint [IsVLArchimedean X] (T : X →ₗ[ℝ] X) :
    IsBandPreserving T ↔ ∀ x y : X, IsVLDisjoint x y → IsVLDisjoint (T x) y := by
  refine ⟨fun hT _ _ hxy ↦ hT.isVLDisjoint hxy, ?_⟩
  intro hT B x hx
  exact (show T x ∈ (B : Set X) from B.eq_disjointComplement_disjointComplement ▸
    (show T x ∈ ((B : Set X)ᵈ)ᵈ from
      fun y hy ↦ hT x y (isVLDisjoint_comm.mp (hy x hx))))

/-- In a space with the projection property, an operator is band-preserving if and only if it
commutes with every band projection. -/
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

/-! ### The modulus of an orthomorphism -/

omit [IsOrderedAddMonoid X] [VectorLattice X] in
private lemma posPart_le_of_le {a b : X} (h : a ≤ b) (hb : 0 ≤ b) : a⁺ ≤ b := by
  rw [posPart_def]; exact sup_le h hb

omit [VectorLattice X] in
private lemma le_of_le_abs_add_of_isVLDisjoint {c q r : X} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : c ≤ |q| + r) (hd : IsVLDisjoint c q) : c ≤ r := by
  have hd' : c ⊓ |q| = 0 := by unfold IsVLDisjoint at hd; rwa [abs_of_nonneg hc] at hd
  calc c = c ⊓ (|q| + r) := (inf_eq_left.mpr h).symm
    _ ≤ c ⊓ |q| + c ⊓ r := inf_le_inf_add_inf_of_nonneg _ _ _ hc (abs_nonneg _) hr
    _ ≤ r := by rw [hd', zero_add]; exact inf_le_right

private lemma abs_map_le_smul {T : X →ₗ[ℝ] X} {x w : X} (hw : ∀ z : X, |z| ≤ x → |T z| ≤ w)
    {δ : ℝ} (hδ : 0 ≤ δ) {z : X} (hz : |z| ≤ δ • x) : |T z| ≤ δ • w := by
  rcases hδ.eq_or_lt with rfl | hδ
  · rw [zero_smul] at hz
    rw [(abs_eq_zero_iff_zero z).mp (le_antisymm hz (abs_nonneg z)), map_zero, abs_zero,
      zero_smul]
  · have h := hw (δ⁻¹ • z) (by
      rw [abs_smul', abs_of_pos (inv_pos.mpr hδ), inv_smul_le_iff_of_pos hδ]; exact hz)
    rw [← smul_inv_smul₀ hδ.ne' z, map_smul, abs_smul', abs_of_pos hδ]
    exact smul_le_smul_of_nonneg_left h hδ.le

private lemma posPart_inf_posPart_le (p q : X) : p⁺ ⊓ q⁺ ≤ (p + q)⁺ := by
  let _ := AddCommGroup.toDistribLattice X
  have h : (p ⊓ q)⁺ = p⁺ ⊓ q⁺ := by simp only [posPart_def]; exact sup_inf_right p q 0
  calc p⁺ ⊓ q⁺ = (p ⊓ q)⁺ := h.symm
    _ ≤ (2 : ℝ) • (p ⊓ q)⁺ := le_smul_of_one_le_left (posPart_nonneg _) one_le_two
    _ = ((2 : ℝ) • (p ⊓ q))⁺ := (posPart_smul_nonneg zero_le_two _).symm
    _ ≤ (p + q)⁺ := posPart_mono (by rw [two_smul]; exact add_le_add inf_le_left inf_le_right)

private lemma posPart_inf_negPart_le_smul {T : X →ₗ[ℝ] X} {x y : X} {ε lam : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hlam : ε ≤ lam) :
    (T x)⁺ ⊓ (T y)⁻ ≤ ε⁻¹ • (T (lam • x - y))⁺ := by
  rw [← posPart_smul_nonneg (inv_nonneg.mpr hε.le), map_sub, map_smul, smul_sub, smul_smul,
    sub_eq_add_neg, ← smul_neg]
  refine (inf_le_inf ?_ ?_).trans (posPart_inf_posPart_le _ _)
  · rw [posPart_smul_nonneg (mul_nonneg (inv_nonneg.mpr hε.le) (hε.le.trans hlam))]
    exact le_smul_of_one_le_left (posPart_nonneg _)
      (by rw [inv_mul_eq_div, one_le_div hε]; exact hlam)
  · rw [posPart_smul_nonneg (inv_nonneg.mpr hε.le), posPart_neg]
    exact le_smul_of_one_le_left (negPart_nonneg _) ((one_le_inv₀ hε).mpr hε1)

namespace IsBandPreserving

private lemma isVLDisjoint_map {T : X →ₗ[ℝ] X} (hT : IsBandPreserving T) {u v : X}
    (h : IsVLDisjoint u v) : IsVLDisjoint (T u) (T v) :=
  isVLDisjoint_comm.mp (hT.isVLDisjoint (isVLDisjoint_comm.mp (hT.isVLDisjoint h)))

private lemma isVLDisjoint_step {T : X →ₗ[ℝ] X} (hT : IsBandPreserving T) {x y w : X}
    (hx : 0 ≤ x) (hw : ∀ z : X, |z| ≤ x → |T z| ≤ w) {ε lam δ α : ℝ} (hδ : 0 ≤ δ)
    (hα : 0 ≤ α) (hαδ : α * δ ≤ ε) (ha : (T x)⁺ ⊓ (T y)⁻ ≤ α • (T (lam • x - y))⁺)
    (hP : IsVLDisjoint ((T x)⁺ ⊓ (T y)⁻ - ε • w)⁺ (T (lam • x - y)⁺)) :
    IsVLDisjoint ((T x)⁺ ⊓ (T y)⁻ - ε • w)⁺ (T ((lam + δ) • x - y)⁺) := by
  have hw0 : 0 ≤ w := (abs_nonneg _).trans (hw 0 (by rwa [abs_zero]))
  have hdec : (y - lam • x)⁺ ≤ (y - (lam + δ) • x)⁺ + δ • x := by
    refine posPart_le_of_le ?_ (add_nonneg (posPart_nonneg _) (smul_nonneg hδ hx))
    calc y - lam • x = (y - (lam + δ) • x) + δ • x := by rw [add_smul]; abel
      _ ≤ _ := add_le_add (le_posPart _) le_rfl
  obtain ⟨y₁, y₂, hy₁, hy₁le, hy₂, hy₂le, hsum⟩ := riesz_decomposition _ _ _
    (posPart_nonneg _) (posPart_nonneg _) (smul_nonneg hδ hx) hdec
  have hsplit : T (lam • x - y) = T (lam • x - y)⁺ - T y₁ - T y₂ := by
    rw [sub_sub, ← map_add, ← hsum, ← map_sub, show y - lam • x = -(lam • x - y) by abel,
      posPart_neg, posPart_sub_negPart]
  have h1 : (T (lam • x - y))⁺ ≤ |T (lam • x - y)⁺| + |T y₁| + |T y₂| := by
    rw [hsplit]
    refine (posPart_le_abs _).trans ?_
    calc |T (lam • x - y)⁺ - T y₁ - T y₂| = |T (lam • x - y)⁺ + -T y₁ + -T y₂| := by
          rw [sub_eq_add_neg, sub_eq_add_neg]
      _ ≤ |T (lam • x - y)⁺| + |-T y₁| + |-T y₂| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = _ := by rw [abs_neg, abs_neg]
  have h2 : α • |T y₂| ≤ ε • w :=
    (smul_le_smul_of_nonneg_left (abs_map_le_smul hw hδ (by rwa [abs_of_nonneg hy₂])) hα).trans
      (by rw [smul_smul]; exact smul_le_smul_of_nonneg_right hαδ hw0)
  have hbound : (T x)⁺ ⊓ (T y)⁻ - ε • w ≤ |α • T (lam • x - y)⁺| + α • |T y₁| := by
    rw [abs_smul', abs_of_nonneg hα, sub_le_iff_le_add]
    calc (T x)⁺ ⊓ (T y)⁻ ≤ α • (|T (lam • x - y)⁺| + |T y₁| + |T y₂|) :=
          ha.trans (smul_le_smul_of_nonneg_left h1 hα)
      _ ≤ _ := by rw [smul_add, smul_add]; exact add_le_add le_rfl h2
  have hc : ((T x)⁺ ⊓ (T y)⁻ - ε • w)⁺ ≤ α • |T y₁| :=
    le_of_le_abs_add_of_isVLDisjoint (posPart_nonneg _) (smul_nonneg hα (abs_nonneg _))
      (posPart_le_of_le hbound (add_nonneg (abs_nonneg _)
        (smul_nonneg hα (abs_nonneg _)))) (hP.smul_right α)
  have hy₁d : IsVLDisjoint y₁ ((lam + δ) • x - y)⁺ :=
    (isVLDisjoint_comm.mp (isVLDisjoint_posPart_negPart _)).mono_left (by
      rw [abs_of_nonneg hy₁, abs_of_nonneg (negPart_nonneg _), ← posPart_neg, neg_sub]
      exact hy₁le)
  exact ((hT.isVLDisjoint_map hy₁d).smul_left α).mono_left (by
    rw [abs_of_nonneg (posPart_nonneg _), abs_smul', abs_of_nonneg hα]; exact hc)

private lemma isVLDisjoint_posPart_map {T : X →ₗ[ℝ] X} (hT : IsBandPreserving T) {x y w : X}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : ∀ z : X, |z| ≤ x → |T z| ≤ w) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsVLDisjoint ((T x)⁺ ⊓ (T y)⁻ - ε • w)⁺ (T (lam • x - y)⁺) := by
  have ind : ∀ n : ℕ, ∀ lam : ℝ, 0 ≤ lam → lam ≤ ε + n * ε ^ 2 →
      IsVLDisjoint ((T x)⁺ ⊓ (T y)⁻ - ε • w)⁺ (T (lam • x - y)⁺) := by
    intro n
    induction n with
    | zero =>
      intro lam h0 h1
      have h := hT.isVLDisjoint_step hx hw (y := y) (ε := ε) (lam := 0) (α := 1) h0 zero_le_one
        (by simp only [CharP.cast_eq_zero, zero_mul, add_zero] at h1; linarith)
        (by rw [zero_smul, zero_sub, map_neg, posPart_neg, one_smul]; exact inf_le_right)
        (by rw [zero_smul, zero_sub, posPart_neg, negPart_eq_zero.mpr hy, map_zero]
            exact isVLDisjoint_zero_right _)
      rwa [zero_add] at h
    | succ n ih =>
      intro lam h0 h1
      by_cases h : lam ≤ ε + n * ε ^ 2
      · exact ih lam h0 h
      · have hμ : ε ≤ ε + n * ε ^ 2 := le_add_of_nonneg_right (by positivity)
        have hd : lam - (ε + n * ε ^ 2) ≤ ε ^ 2 := by push_cast at h1; linarith
        have h := not_le.mp h
        have hs := hT.isVLDisjoint_step hx hw (y := y) (δ := lam - (ε + n * ε ^ 2)) (by linarith)
          (inv_nonneg.mpr hε.le) (by rw [inv_mul_le_iff₀ hε]; nlinarith)
          (posPart_inf_negPart_le_smul hε hε1 hμ) (ih _ (by linarith) le_rfl)
        rwa [add_sub_cancel] at hs
  obtain ⟨n, hn⟩ := exists_nat_ge (lam / ε ^ 2)
  refine ind n lam hlam ?_
  have := (div_le_iff₀ (by positivity)).mp hn
  linarith

end IsBandPreserving

namespace IsOrthomorphism

variable [IsVLArchimedean X]

/-- **Meyer's lemma**: The positive and negative parts of the images of positive vectors
under an orthomorphism are disjoint. -/
private lemma posPart_map_inf_negPart_map {T : X →ₗ[ℝ] X} (hT : IsOrthomorphism T) {x y : X}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (T x)⁺ ⊓ (T y)⁻ = 0 := by
  obtain ⟨w, hw0, hw⟩ := hT.1 x hx
  obtain ⟨v, hv0, hv⟩ := hT.1 y hy
  have ha0 : 0 ≤ (T x)⁺ ⊓ (T y)⁻ := le_inf (posPart_nonneg _) (negPart_nonneg _)
  have hc : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (T x)⁺ ⊓ (T y)⁻ ≤ ε • w := by
    intro ε hε hε1
    have hcx : ((T x)⁺ ⊓ (T y)⁻ - ε • w)⁺ ≤ (T x)⁺ :=
      posPart_le_of_le ((sub_le_self _ (smul_nonneg hε.le hw0)).trans inf_le_left)
        (posPart_nonneg _)
    have hcn : ∀ n : ℕ, n • ((T x)⁺ ⊓ (T y)⁻ - ε • w)⁺ ≤ v := by
      intro n
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      have hsplit : T ((n : ℝ) • x) = T ((n : ℝ) • x - y)⁺ + T ((n : ℝ) • x ⊓ y) := by
        rw [← map_add, ← sub_inf_eq_posPart, sub_add_cancel]
      have hle : (n : ℝ) • ((T x)⁺ ⊓ (T y)⁻ - ε • w)⁺ ≤ |T ((n : ℝ) • x - y)⁺| + v := by
        refine (smul_le_smul_of_nonneg_left hcx (Nat.cast_nonneg n)).trans ?_
        rw [← posPart_smul_nonneg (Nat.cast_nonneg n), ← map_smul, hsplit]
        refine (posPart_le_abs _).trans ((abs_add_le _ _).trans (add_le_add le_rfl (hv _ ?_)))
        rw [abs_of_nonneg (le_inf (smul_nonneg (Nat.cast_nonneg n) hx) hy)]
        exact inf_le_right
      exact le_of_le_abs_add_of_isVLDisjoint (smul_nonneg (Nat.cast_nonneg n)
        (posPart_nonneg _)) hv0 hle
        ((hT.2.isVLDisjoint_posPart_map hx hy hw hε hε1 (Nat.cast_nonneg n)).smul_left _)
    exact sub_nonpos.mp (posPart_eq_zero.mp
      (IsVLArchimedean.eq_zero_of_nonneg_of_forall_nsmul_le (posPart_nonneg _) hcn))
  refine IsVLArchimedean.eq_zero_of_nonneg_of_forall_nsmul_le ha0 (y := w) fun n ↦ ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  calc (n : ℝ) • ((T x)⁺ ⊓ (T y)⁻) ≤ ((n : ℝ) + 1) • ((T x)⁺ ⊓ (T y)⁻) :=
        smul_le_smul_of_nonneg_right (by linarith) ha0
    _ ≤ ((n : ℝ) + 1) • (((n : ℝ) + 1)⁻¹ • w) :=
        smul_le_smul_of_nonneg_left (hc _ (inv_pos.mpr hn)
          (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))) hn.le
    _ = w := smul_inv_smul₀ hn.ne' w

private lemma abs_map_add_of_nonneg {T : X →ₗ[ℝ] X} (hT : IsOrthomorphism T) {x y : X}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : |T (x + y)| = |T x| + |T y| := by
  have hd : ∀ {u v : X}, 0 ≤ u → 0 ≤ v → IsVLDisjoint (T u)⁺ (T v)⁻ := fun hu hv ↦
    isVLDisjoint_of_inf_eq_zero (hT.posPart_map_inf_negPart_map hu hv)
  have hPN : IsVLDisjoint ((T x)⁺ + (T y)⁺) (-((T x)⁻ + (T y)⁻)) :=
    (IsVLDisjoint.add_left (IsVLDisjoint.add_right (hd hx hx) (hd hx hy))
      (IsVLDisjoint.add_right (hd hy hx) (hd hy hy))).mono_right (abs_neg _).le
  have heq : T (x + y) = ((T x)⁺ + (T y)⁺) + -((T x)⁻ + (T y)⁻) :=
    calc T (x + y) = ((T x)⁺ - (T x)⁻) + ((T y)⁺ - (T y)⁻) := by
          rw [posPart_sub_negPart, posPart_sub_negPart, map_add]
      _ = _ := by abel
  rw [heq, abs_add_of_isVLDisjoint hPN, abs_neg,
    abs_of_nonneg (add_nonneg (posPart_nonneg _) (posPart_nonneg _)),
    abs_of_nonneg (add_nonneg (negPart_nonneg _) (negPart_nonneg _)),
    ← posPart_add_negPart (T x), ← posPart_add_negPart (T y)]
  abel

/-- The modulus of an orthomorphism, built as the positive extension of `x ↦ |T x|`. -/
private noncomputable def absOp {T : X →ₗ[ℝ] X} (hT : IsOrthomorphism T) : X →ₗ[ℝ] X :=
  Positive.extension (τ := fun x ↦ |T x|) (fun _ _ ↦ abs_nonneg _)
    (fun _ _ hx hy ↦ hT.abs_map_add_of_nonneg hx hy)

private lemma absOp_apply {T : X →ₗ[ℝ] X} (hT : IsOrthomorphism T) {x : X} (hx : 0 ≤ x) :
    absOp hT x = |T x| :=
  Positive.extension_nonneg _ _ hx

private lemma isLUB_absOp {T : X →ₗ[ℝ] X} (hT : IsOrthomorphism T) :
    IsLUB ({T, -T} : Set (X →ₗ[ℝ] X)) hT.absOp := by
  refine ⟨fun S hS ↦ ?_, fun R hR ↦ ?_⟩
  · rcases hS with rfl | rfl
    · exact Positive.le_iff.mpr fun x hx ↦ by rw [hT.absOp_apply hx]; exact le_abs_self _
    · exact Positive.le_iff.mpr fun x hx ↦ by
        rw [hT.absOp_apply hx, LinearMap.neg_apply]; exact neg_le_abs _
  · have h1 := Positive.le_iff.mp (hR (Set.mem_insert _ _))
    have h2 := Positive.le_iff.mp (hR (Set.mem_insert_of_mem _ rfl))
    exact Positive.le_iff.mpr fun x hx ↦ by
      rw [hT.absOp_apply hx]; exact abs_le'.mpr ⟨h1 x hx, h2 x hx⟩

private lemma isOrthomorphism_absOp {T : X →ₗ[ℝ] X} (hT : IsOrthomorphism T) :
    IsOrthomorphism hT.absOp := by
  refine ⟨Positive.isOrderBounded (Positive.extension_positive _ _), fun B x hx ↦ ?_⟩
  have hB : ∀ {z : X}, z ∈ B → |T z| ∈ B := fun hz ↦ B.abs_mem (hT.2 B _ hz)
  rw [← posPart_sub_negPart x, map_sub, hT.absOp_apply (posPart_nonneg x),
    hT.absOp_apply (negPart_nonneg x)]
  exact B.toSubmodule.sub_mem (hB (B.solid (B.abs_mem hx) (posPart_nonneg x) (posPart_le_abs x)))
    (hB (B.solid (B.abs_mem hx) (negPart_nonneg x) (negPart_le_abs x)))

/-- On an Archimedean vector lattice, every orthomorphism `T` has a modulus. -/
theorem exists_isLUB {T : X →ₗ[ℝ] X} (hT : IsOrthomorphism T) :
    ∃ S : X →ₗ[ℝ] X, IsLUB ({T, -T} : Set (X →ₗ[ℝ] X)) S :=
  ⟨hT.absOp, hT.isLUB_absOp⟩

/-- The modulus of an orthomorphism is computed pointwise: `|T| x = |T x|` for `x ≥ 0`. -/
theorem apply_eq_abs_of_isLUB {T S : X →ₗ[ℝ] X} (hT : IsOrthomorphism T)
    (hS : IsLUB ({T, -T} : Set (X →ₗ[ℝ] X)) S) {x : X} (hx : 0 ≤ x) : S x = |T x| := by
  rw [hS.unique (hT.isLUB_absOp)]
  exact hT.absOp_apply hx

/-- The modulus of an orthomorphism is an orthomorphism. -/
theorem isOrthomorphism_of_isLUB {T S : X →ₗ[ℝ] X} (hT : IsOrthomorphism T)
    (hS : IsLUB ({T, -T} : Set (X →ₗ[ℝ] X)) S) : IsOrthomorphism S :=
  hS.unique (hT.isLUB_absOp) ▸ hT.isOrthomorphism_absOp

/-- The supremum of two orthomorphisms, `2⁻¹ • (S + T + |T - S|)`. -/
private noncomputable def supOp {S T : X →ₗ[ℝ] X} (hS : IsOrthomorphism S)
    (hT : IsOrthomorphism T) : X →ₗ[ℝ] X :=
  (2⁻¹ : ℝ) • (S + T + (hT.sub hS).absOp)

/-- The infimum of two orthomorphisms, `2⁻¹ • (S + T - |T - S|)`. -/
private noncomputable def infOp {S T : X →ₗ[ℝ] X} (hS : IsOrthomorphism S)
    (hT : IsOrthomorphism T) : X →ₗ[ℝ] X :=
  (2⁻¹ : ℝ) • (S + T - (hT.sub hS).absOp)

/-- The supremum of orthomorphisms is computed pointwise on positive elements. -/
private lemma supOp_apply {S T : X →ₗ[ℝ] X} (hS : IsOrthomorphism S) (hT : IsOrthomorphism T)
    {x : X} (hx : 0 ≤ x) : supOp hS hT x = S x ⊔ T x := by
  rw [supOp, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply,
    (hT.sub hS).absOp_apply hx, LinearMap.sub_apply, sup_eq_half_smul_add_add_abs_sub' ℝ]

/-- The infimum of orthomorphisms is computed pointwise on positive elements. -/
private lemma infOp_apply {S T : X →ₗ[ℝ] X} (hS : IsOrthomorphism S) (hT : IsOrthomorphism T)
    {x : X} (hx : 0 ≤ x) : infOp hS hT x = S x ⊓ T x := by
  rw [infOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    (hT.sub hS).absOp_apply hx, LinearMap.sub_apply, inf_eq_half_smul_add_sub_abs_sub' ℝ]

/-- The supremum of orthomorphisms is again an orthomorphism. -/
private lemma isOrthomorphism_supOp {S T : X →ₗ[ℝ] X} (hS : IsOrthomorphism S)
    (hT : IsOrthomorphism T) : IsOrthomorphism (supOp hS hT) :=
  ((hS.add hT).add (hT.sub hS).isOrthomorphism_absOp).smul _

/-- The infimum of orthomorphisms is again an orthomorphism. -/
private lemma isOrthomorphism_infOp {S T : X →ₗ[ℝ] X} (hS : IsOrthomorphism S)
    (hT : IsOrthomorphism T) : IsOrthomorphism (infOp hS hT) :=
  ((hS.add hT).sub (hT.sub hS).isOrthomorphism_absOp).smul _

end IsOrthomorphism

/-! ### The vector lattice of orthomorphisms -/

/-- The real subalgebra of orthomorphisms. -/
def orth (X : Type*) [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [VectorLattice X] : Subalgebra ℝ (Module.End ℝ X) where
  carrier := {T | IsOrthomorphism T}
  add_mem' := IsOrthomorphism.add
  mul_mem' := IsOrthomorphism.comp
  algebraMap_mem' r := by
    simpa only [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, Set.mem_ofPred_eq] using
      (IsOrthomorphism.id (X := X)).smul r

/-- An operator belongs to `orth X` if and only if it is an orthomorphism. -/
@[simp]
theorem mem_orth {T : Module.End ℝ X} : T ∈ orth X ↔ IsOrthomorphism T :=
  Iff.rfl

/-- Elements of `orth X` act on `X` as their underlying operators. -/
instance : FunLike (orth X) X X where
  coe S := (S : Module.End ℝ X)
  coe_injective _ _ h := Subtype.ext (LinearMap.coe_injective h)

/-- Applying an element of `orth X` agrees with applying its underlying operator. -/
@[simp]
theorem orth_coe_apply (S : orth X) (x : X) : (S : Module.End ℝ X) x = S x :=
  rfl

variable [IsVLArchimedean X]

private noncomputable def orthSup (S T : orth X) : orth X :=
  ⟨IsOrthomorphism.supOp (mem_orth.mp S.2) (mem_orth.mp T.2),
    mem_orth.mpr (IsOrthomorphism.isOrthomorphism_supOp _ _)⟩

private noncomputable def orthInf (S T : orth X) : orth X :=
  ⟨IsOrthomorphism.infOp (mem_orth.mp S.2) (mem_orth.mp T.2),
    mem_orth.mpr (IsOrthomorphism.isOrthomorphism_infOp _ _)⟩

private lemma orthSup_apply (S T : orth X) {x : X} (hx : 0 ≤ x) :
    (orthSup S T : Module.End ℝ X) x = (S : Module.End ℝ X) x ⊔ (T : Module.End ℝ X) x :=
  IsOrthomorphism.supOp_apply (mem_orth.mp S.2) (mem_orth.mp T.2) hx

private lemma orthInf_apply (S T : orth X) {x : X} (hx : 0 ≤ x) :
    (orthInf S T : Module.End ℝ X) x = (S : Module.End ℝ X) x ⊓ (T : Module.End ℝ X) x :=
  IsOrthomorphism.infOp_apply (mem_orth.mp S.2) (mem_orth.mp T.2) hx

/-- On an Archimedean vector lattice, `orth X` is a lattice for the order inherited from the
space of operators, with suprema and infima computed pointwise on positive vectors. -/
noncomputable instance : Lattice (orth X) :=
  { (inferInstance : PartialOrder (orth X)) with
    sup := orthSup
    inf := orthInf
    le_sup_left := fun S T ↦ Positive.le_iff.mpr fun x hx ↦ by
      rw [orthSup_apply _ _ hx]; exact le_sup_left
    le_sup_right := fun S T ↦ Positive.le_iff.mpr fun x hx ↦ by
      rw [orthSup_apply _ _ hx]; exact le_sup_right
    sup_le := fun S T R hSR hTR ↦ Positive.le_iff.mpr fun x hx ↦ by
      rw [orthSup_apply _ _ hx]
      exact sup_le (Positive.le_iff.mp hSR x hx) (Positive.le_iff.mp hTR x hx)
    inf_le_left := fun S T ↦ Positive.le_iff.mpr fun x hx ↦ by
      rw [orthInf_apply _ _ hx]; exact inf_le_left
    inf_le_right := fun S T ↦ Positive.le_iff.mpr fun x hx ↦ by
      rw [orthInf_apply _ _ hx]; exact inf_le_right
    le_inf := fun S T R hRS hRT ↦ Positive.le_iff.mpr fun x hx ↦ by
      rw [orthInf_apply _ _ hx]
      exact le_inf (Positive.le_iff.mp hRS x hx) (Positive.le_iff.mp hRT x hx) }

/-- The order of `orth X` is compatible with addition. -/
instance : IsOrderedAddMonoid (orth X) where
  add_le_add_left S T h R := Positive.le_iff.mpr fun x hx ↦ by
    simp only [Subalgebra.coe_add, LinearMap.add_apply]
    exact add_le_add (Positive.le_iff.mp h x hx) le_rfl

/-- The **Bigard-Keimel-Conrad-Diem theorem**: On an Archimedean vector lattice,
`orth X` is a vector lattice for the usual operator order. -/
noncomputable instance : VectorLattice (orth X) :=
  { (inferInstance : Module ℝ (orth X)) with
    smul_le_smul_of_nonneg_left := fun r hr S T h ↦ Positive.le_iff.mpr fun x hx ↦ by
      simp only [Subalgebra.coe_smul, LinearMap.smul_apply]
      exact smul_le_smul_of_nonneg_left (Positive.le_iff.mp h x hx) hr }

/-- The supremum in `orth X` is computed pointwise on positive vectors. -/
theorem orth_sup_apply (S T : orth X) {x : X} (hx : 0 ≤ x) : (S ⊔ T) x = S x ⊔ T x :=
  orthSup_apply S T hx

/-- The infimum in `orth X` is computed pointwise on positive vectors. -/
theorem orth_inf_apply (S T : orth X) {x : X} (hx : 0 ≤ x) : (S ⊓ T) x = S x ⊓ T x :=
  orthInf_apply S T hx

/-- The modulus in `orth X` is computed pointwise on positive vectors. -/
theorem orth_abs_apply (S : orth X) {x : X} (hx : 0 ≤ x) : |S| x = |S x| := by
  change (S ⊔ -S) x = S x ⊔ -S x
  rw [orth_sup_apply _ _ hx]
  rfl

/-- The positive part in `orth X` is computed pointwise on positive vectors. -/
theorem orth_posPart_apply (S : orth X) {x : X} (hx : 0 ≤ x) : S⁺ x = (S x)⁺ := by
  change (S ⊔ 0) x = S x ⊔ 0
  rw [orth_sup_apply _ _ hx]
  rfl

/-- The negative part in `orth X` is computed pointwise on positive vectors. -/
theorem orth_negPart_apply (S : orth X) {x : X} (hx : 0 ≤ x) : S⁻ x = (S x)⁻ := by
  change (-S ⊔ 0) x = -S x ⊔ 0
  rw [orth_sup_apply _ _ hx]
  rfl
