import Pullback

/-!
# From the physical system to the graph equation

The coordinates of the chart and of physical space are identified before
replacing the label coordinate by Φ. The resulting map has a derivative
in each specified direction, computed below. Composing the physical state
with this map gives the three pullback identities of Section 4. Multiplying
the transformed equation by J avoids division at this stage.
-/

namespace Cusp.FromGraph

open Filter Frame Normal Chain
open scoped Topology ContDiff
noncomputable section

variable {κ ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ} {α : D →L[ℝ] ℝ} {Φ : D → ℝ} {x : D}

/-- Replace the coordinate α(z) by the position Φ(z), retaining the
component of z in the kernel of α. -/
def graphMap (e : κ → D) (a : κ) (α : D →L[ℝ] ℝ) (Φ : D → ℝ) (z : D) : D :=
  z + (Φ z - α z) • e a

theorem graphMap_deriv (e : κ → D) (a : κ) (α : D →L[ℝ] ℝ)
    (hΦ : DifferentiableAt ℝ Φ x) :
    HasFDerivAt (graphMap e a α Φ)
      (ContinuousLinearMap.id ℝ D + (fderiv ℝ Φ x - α).smulRight (e a)) x :=
  (hasFDerivAt_id x).add ((hΦ.hasFDerivAt.sub α.hasFDerivAt).smul_const (e a))

theorem graphMap_directions (hΦ : DifferentiableAt ℝ Φ x)
    (ht : α (e t) = 0) (ha : α (e a) = 1) (hy : ∀ i, α (e (y i)) = 0) :
    mixed e [t] (graphMap e a α Φ) x = e t + mixed e [t] Φ x • e a ∧
    mixed e [a] (graphMap e a α Φ) x = mixed e [a] Φ x • e a ∧
    ∀ i, mixed e [y i] (graphMap e a α Φ) x = e (y i) + mixed e [y i] Φ x • e a := by
  have hd (k : κ) : mixed e [k] (graphMap e a α Φ) x =
      e k + (mixed e [k] Φ x - α (e k)) • e a :=
    DFunLike.congr_fun (graphMap_deriv e a α hΦ).fderiv (e k)
  refine ⟨by rw [hd, ht, sub_zero], ?_, fun i => by rw [hd, hy, sub_zero]⟩
  rw [hd, ha, sub_smul, one_smul]
  abel

/-- The chain rule for any differentiable chart with the prescribed
columns. All derivatives on the right are taken at the physical point. -/
theorem physical_derivatives {X : D → D} {U b : D → E} {J τ : ℝ} {K : ι → ℝ}
    (hX : DifferentiableAt ℝ X x) (hb : DifferentiableAt ℝ b (X x))
    (hu : U =ᶠ[𝓝 x] b ∘ X)
    (ht : mixed e [t] X x = e t + τ • e a)
    (ha : mixed e [a] X x = J • e a)
    (hy : ∀ i, mixed e [y i] X x = e (y i) + K i • e a) :
    mixed e [t] U x = mixed e [t] b (X x) + τ • mixed e [a] b (X x) ∧
    mixed e [a] U x = J • mixed e [a] b (X x) ∧
    ∀ i, mixed e [y i] U x = mixed e [y i] b (X x) + K i • mixed e [a] b (X x) := by
  have hd (k : κ) : mixed e [k] U x = fderiv ℝ b (X x) (mixed e [k] X x) :=
    DFunLike.congr_fun ((hb.hasFDerivAt.comp x hX.hasFDerivAt).congr_of_eventuallyEq
      hu).fderiv (e k)
  constructor
  · rw [hd, ht, map_add, map_smul]
    rfl
  constructor
  · rw [hd, ha, map_smul]
    rfl
  · intro i
    rw [hd, hy, map_add, map_smul]
    rfl

variable [Fintype ι]

/-- Inserting the derivatives into the differential equation cancels the
graph velocity and the transverse terms in the longitudinal symbol. -/
theorem pullback_balance {A M : E →L[ℝ] E} {B : ι → E →L[ℝ] E}
    {K : ι → ℝ} {Λ : ℝ} {bt bx : E} {bY : ι → E}
    (hA : A = M + Λ • ContinuousLinearMap.id ℝ E + ∑ i, K i • B i)
    (he : bt + A bx + (∑ i, B i (bY i)) = 0) (J τ : ℝ) :
    J • ((bt + τ • bx) + (∑ i, B i (bY i + K i • bx))) +
      (M + (Λ - τ) • ContinuousLinearMap.id ℝ E) (J • bx) = 0 := by
  rw [map_smul, ← smul_add]
  suffices (bt + τ • bx) + (∑ i, B i (bY i + K i • bx)) +
      (M + (Λ - τ) • ContinuousLinearMap.id ℝ E) bx = 0 by rw [this, smul_zero]
  rw [hA] at he
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    Finset.sum_add_distrib, sub_smul] at he ⊢
  rw [← he]
  abel

/-- The differential equation and differentiability of the field b are
assumed in physical coordinates. The symbol identity is local in (U,K).
Only the values of the pulled back state are identified with the graph. -/
structure Physical (e : κ → D) (t a : κ) (y : ι → κ) (s : Symbols ι E)
    (u : D → Q ι E) (Φ : D → ℝ) (α : D →L[ℝ] ℝ) (b : D → E)
    (A : E → E →L[ℝ] E) (x : D) : Prop where
  time : α (e t) = 0
  label : α (e a) = 1
  transverse : ∀ i, α (e (y i)) = 0
  pull : (fun z => (u z).1) =ᶠ[𝓝 x] b ∘ graphMap e a α Φ
  solution : ∀ᶠ p in 𝓝 (graphMap e a α Φ x), DifferentiableAt ℝ b p ∧
    mixed e [t] b p + A (b p) (mixed e [a] b p) +
      (∑ i, s.D i (b p) (mixed e [y i] b p)) = 0
  matrix : ∀ᶠ p in 𝓝 (Symbols.uk (u x)), A p.1 =
    s.M p + s.Λ p • ContinuousLinearMap.id ℝ E + ∑ i, p.2 i • s.D i p.1

variable {s : Symbols ι E} {u v : D → Q ι E} {b : D → E} {A : E → E →L[ℝ] E}

/-- Fixing U in the symbol relation gives the slope identity used to
differentiate the normal matrix. -/
theorem Physical.shifted (hp : Physical e t a y s u Φ α b A x) :
    s.ShiftedAt (u x) := by
  refine ⟨A (u x).1, ?_⟩
  have hc : ContinuousAt (fun k : ι → ℝ => ((u x).1, k)) (G ι E (u x)).2 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually hp.matrix] with k hk
  change A (u x).1 = s.M ((u x).1,k) + s.Λ ((u x).1,k) • ContinuousLinearMap.id ℝ E +
    ∑ i, k i • s.D i (u x).1 at hk
  rw [hk, add_sub_cancel_right, add_sub_cancel_right]

namespace Compatible

variable (h : Compatible e a y s u v Φ x)
include h

/-- The derivative of the graph label equals the derivative of the
coordinate α. This is the time constraint when α(eₜ) = 0. -/
theorem label_direction {Ustar : E} (k : κ)
    (hl : ∀ᶠ z in 𝓝 x, s.ℓ ((u z).1 - Ustar) = α z) :
    ∀ᶠ z in 𝓝 x, s.ℓ (mixed e [k] (fun w => (u w).1) z) = α (e k) := by
  have he : (s.ℓ ∘ fun z => (u z).1 - Ustar) =ᶠ[𝓝 x] α := hl
  filter_upwards [he.eventuallyEq_nhds] with z hz
  have hu := ((contDiff_infty_iff_fderiv.mp h.graph).1 z).hasFDerivAt.fst
  have hd := s.ℓ.hasFDerivAt.comp z (hu.sub_const Ustar)
  have eq := (hd.congr_of_eventuallyEq hz.symm).unique α.hasFDerivAt
  change s.ℓ (fderiv ℝ (fun w => (u w).1) z (e k)) = _
  rw [hu.fderiv]
  exact DFunLike.congr_fun eq (e k)

theorem label_time {Ustar : E} (ht : α (e t) = 0)
    (hl : ∀ᶠ z in 𝓝 x, s.ℓ ((u z).1 - Ustar) = α z) :
    ∀ᶠ z in 𝓝 x, s.ℓ (mixed e [t] (fun w => (u w).1) z) = 0 :=
  (h.label_direction t hl).mono fun _ he => he.trans ht

/-- The pullback equation holds throughout a neighborhood, so the value
equations can subsequently be differentiated there. No lower bound or
nonvanishing hypothesis on J enters this result. -/
theorem physical_pulled (hp : Physical e t a y s u Φ α b A x) :
    ∀ᶠ z in 𝓝 x, Pulled e t a s u Φ z := by
  have hΦ := (contDiff_infty_iff_fderiv.mp h.potential).1
  have hx := (graphMap_deriv e a α (hΦ x)).continuousAt
  have hc : ContinuousAt (fun z => Symbols.uk (u z)) x :=
    h.graph_at.continuousAt.fst.prodMk h.graph_at.continuousAt.snd.fst.snd
  have hy : ∀ᶠ z in 𝓝 x, ∀ i, mixed e [y i] Φ z = (u z).2.1.2 i :=
    eventually_all.mpr h.phi_y
  have hw : ∀ᶠ z in 𝓝 x, ∀ i, mixed e [y i] (fun w => (u w).1) z = (u z).2.2.2 i :=
    eventually_all.mpr h.state_y
  filter_upwards [hx.eventually hp.solution, hc.eventually hp.matrix,
    hp.pull.eventuallyEq_nhds, h.phi_a, hy, hw] with z hs hm hu hj hk hW
  obtain ⟨ht, ha, htang⟩ := graphMap_directions (hΦ z) hp.time hp.label hp.transverse
  rw [hj] at ha
  simp only [hk] at htang
  obtain ⟨hUt, hUa, hUy⟩ := physical_derivatives (graphMap_deriv e a α (hΦ z)).differentiableAt
    hs.1 hu ht ha htang
  have he := hs.2
  have hb : b (graphMap e a α Φ z) = (u z).1 := hu.self_of_nhds.symm
  rw [hb] at he
  have hWi (i : ι) := (hW i).symm.trans (hUy i)
  unfold Pulled
  simp only [hUt, hUa, hWi]
  exact pullback_balance hm he _ _

/-- Differentiating the label of the pulled back state gives the
reciprocal identity. It supplies nonvanishing of the spacing on the
physical chart, without a lower bound on the derivative of b. -/
theorem reciprocal_spacing {Ustar : E} (hp : Physical e t a y s u Φ α b A x)
    (hl : ∀ᶠ z in 𝓝 x, s.ℓ ((u z).1 - Ustar) = α z) :
    ∀ᶠ z in 𝓝 x, (u z).2.1.1 * s.ℓ (mixed e [a] b (graphMap e a α Φ z)) = 1 := by
  have hΦ := (contDiff_infty_iff_fderiv.mp h.potential).1
  have hx := (graphMap_deriv e a α (hΦ x)).continuousAt
  filter_upwards [hx.eventually hp.solution, hp.pull.eventuallyEq_nhds,
    h.phi_a, h.label_direction a hl] with z hs hu hj hz
  obtain ⟨ht, ha, hy⟩ := graphMap_directions (hΦ z) hp.time hp.label hp.transverse
  have he := (physical_derivatives (graphMap_deriv e a α (hΦ z)).differentiableAt
    hs.1 hu ht ha hy).2.1
  rw [he, hj, map_smul, smul_eq_mul, hp.label] at hz
  exact hz

/-- Combining the graph calculation with the eigenvector equation
recovers both value equations from the physical system. -/
theorem physical_evolution [DecidableEq ι] {Ustar : E}
    (hp : Physical e t a y s u Φ α b A x)
    (hl : ∀ᶠ z in 𝓝 x, s.ℓ ((u z).1 - Ustar) = α z)
    (hR : ∀ᶠ z in 𝓝 x, s.M (Symbols.uk (u z)) (s.R (Symbols.uk (u z))) = 0) :
    Evolution e t a y s u v Φ x := by
  have hj : ∀ᶠ z in 𝓝 x, (u z).2.1.1 ≠ 0 := by
    filter_upwards [h.reciprocal_spacing hp hl] with z hz
    intro he
    rw [he, zero_mul] at hz
    exact zero_ne_one hz
  exact h.evolution hp.shifted hj (h.label_time hp.time hl) hR (h.physical_pulled hp)

end Compatible
end
end Cusp.FromGraph
