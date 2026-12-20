import StripIntegration
import Germ
import SpacingLines

/-!
# Periodic fields on the paired faces

It suffices for the graph and reference to agree in translated
neighborhoods of the paired points. Translations commute with every
ordered directional derivative. Thus the test for the flux requires
no separate matching assumptions for derivatives.
-/

namespace Cusp.StripNorm
open Frame Chain Set Filter
open scoped Topology

variable {κ ι D E Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mixed_translate (e : κ → D) (α : List κ) (f : D → E) (p : D) :
    mixed e α (fun x => f (x + p)) = fun x => mixed e α f (x + p) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    have h : directional e i (fun x => f (x + p)) = fun x => directional e i f (x + p) := by
      funext x
      simp only [directional, fderiv_comp_add_right]
    rw [mixed_cons, mixed_cons, h, ih]

variable [Fintype ι] {face : ι → Ω → Ω → Prop} {e : κ → D} {q r : D → Q ι E}
  {X : ℝ → Ω → D} {t₀ t₁ : ℝ}

theorem Periodic.of_local
    (h : ∀ τ ∈ Icc t₀ t₁, ∀ i z v, face i z v → ∃ p : D, X τ z + p = X τ v ∧
      q =ᶠ[𝓝 (X τ z)] (fun x => q (x + p)) ∧ r =ᶠ[𝓝 (X τ z)] (fun x => r (x + p))) :
    Periodic face e q r X t₀ t₁ := by
  constructor
  · intro τ ht i z v hz
    obtain ⟨p,hp,hq,_⟩ := h τ ht i z v hz
    rw [← hp]
    exact hq.eq_of_nhds
  · intro τ ht i z v hz α
    obtain ⟨p,hp,hq,hr⟩ := h τ ht i z v hz
    have hf : q-r =ᶠ[𝓝 (X τ z)] (fun x => (q-r) (x+p)) := hq.sub hr
    have he := (Germ.mixed_eventuallyEq e α hf).eq_of_nhds
    rw [mixed_translate] at he
    rw [← hp]
    exact he

theorem Periodic.of_translations (p : ι → D)
    (hx : ∀ τ ∈ Icc t₀ t₁, ∀ i z v, face i z v → X τ z + p i = X τ v)
    (hq : ∀ i, Function.Periodic q (p i)) (hr : ∀ i, Function.Periodic r (p i)) :
    Periodic face e q r X t₀ t₁ :=
  Periodic.of_local fun τ ht i z v hz =>
    ⟨p i, hx τ ht i z v hz, Eventually.of_forall fun x => (hq i x).symm,
      Eventually.of_forall fun x => (hr i x).symm⟩

theorem SpacingMatch.of_local (e : κ → D) (i : κ) {F : D → ℝ} {x x' p : D}
    (hx : x + p = x') (hf : F =ᶠ[𝓝 x] (fun y => F (y + p))) :
    SpacingMatch e i F x x' := by
  have he := (Germ.mixed_eventuallyEq e [i,i] hf).eq_of_nhds
  rw [mixed_translate] at he
  rw [← hx]
  exact ⟨hf.eq_of_nhds, he⟩

theorem SpacingMatch.of_translation (e : κ → D) (i : κ) {F : D → ℝ} {x x' p : D}
    (hx : x + p = x') (hf : Function.Periodic F p) : SpacingMatch e i F x x' :=
  SpacingMatch.of_local e i hx (Eventually.of_forall fun y => (hf y).symm)

end Cusp.StripNorm
