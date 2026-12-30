import MHDFourCusp.GeneralJetPosition

/-!
# Integrating the three physical rates up to the separation section

Use the label of the target for all three integrations. Only the
backward characteristic segment in the original subgraph is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 570000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Triple
open PlaneRays (Profile Background X α event)
open PlaneFlow (Below)
open PlaneEquations (Point pulled amplitude)
open Interaction (graph spacing)
open Bootstrap (q)
open scoped ContDiff

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {φ : ℝ → State}
    {b τ C R M ε : ℝ} {z : Point} {i : Family}

theorem section_integrals (bg : Background T U b K) (hb : b ∈ fields) (h : PlaneProfile φ)
    (hz : Below T z) (ht : z.1 = τ)
    (rates : ∀ w, Below T w → w.1 ≤ τ →
        let y := q (α U) i w
        let F := free b φ i
        ‖lift (0,1) (dir (1,0) (amplitude i U (X U i))) y -
          ε^2 • lift (0,1) (sourceV i ∘ F) y‖ ≤ C * ε^3 ∧
        ‖lift (0,1) (dir (1,0) (spacing (X U i))) y -
          ε • lift (0,1) (sourceJ i ∘ F) y‖ ≤ C * ε^2 ∧
        ‖lift (0,1) (dir (1,0) (pulled U (X U i))) y -
          ε • lift (0,1) (sourceU i ∘ F) y‖ ≤ C * ε^2) :
    let a := α U i z
    let F := free b φ i
    let V := amplitude i U (X U i)
    let J := spacing (X U i)
    let P := pulled U (X U i)
    ‖lift (0,1) V (τ,a) - lift (0,1) V (0,a) -
      ε^2 • Triple.integral (sourceV i ∘ F) τ a‖ ≤ C*ε^3*τ ∧
    ‖lift (0,1) J (τ,a) - lift (0,1) J (0,a) -
      ε • Triple.integral (sourceJ i ∘ F) τ a‖ ≤ C*ε^2*τ ∧
    ‖lift (0,1) P (τ,a) - lift (0,1) P (0,a) -
      ε • Triple.integral (sourceU i ∘ F) τ a‖ ≤ C*ε^2*τ := by
  subst τ
  have hh (s) (hs : s ∈ Icc 0 z.1) := smooth_ray bg hz i hs
  have hw (s) (hs : s ∈ Icc 0 z.1) :=
    rates _ (bg.event_below i hz hs) hs.2
  have he (s) (hs : s ∈ Icc 0 z.1) :
      q (α U) i (event U i z s) = (s,α U i z) :=
    Prod.ext rfl (bg.own_label i hz hs)
  obtain ⟨hv,hj,hu⟩ := smooth_sources hb h i
  refine ⟨integral_bound hz.1 (fun s hs => (hh s hs).mono fun _ h => h.1) hv ?_,
    integral_bound hz.1 (fun s hs => (hh s hs).mono fun _ h => h.2.1) hj ?_,
    integral_bound hz.1 (fun s hs => (hh s hs).mono fun _ h => h.2.2) hu ?_⟩
  · intro s hs
    have h₁ := (hw s hs).1
    rwa [he s hs] at h₁
  · intro s hs
    have h₁ := (hw s hs).2.1
    rwa [he s hs] at h₁
  · intro s hs
    have h₁ := (hw s hs).2.2
    rwa [he s hs] at h₁

theorem amplitude_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v v₀ f g h : E}
    (h₁ : ‖v-v₀-ε^2 • (g-h)‖ ≤ C*ε^3*τ)
    (h₂ : ‖v₀-ε • f-ε^2 • h‖ ≤ M*ε^3) :
    ‖v-ε • f-ε^2 • g‖ ≤ (C*τ+M)*ε^3 := by
  have he : v-ε • f-ε^2 • g = (v-v₀-ε^2 • (g-h)) + (v₀-ε • f-ε^2 • h) := by
    rw [smul_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem state_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v v₀ f g : E}
    (h₁ : ‖v-(v₀+ε • f)-ε • (g-f)‖ ≤ C*ε^2*τ) :
    ‖v-v₀-ε • g‖ ≤ C*τ*ε^2 := by
  have he : v-v₀-ε • g = v-(v₀+ε • f)-ε • (g-f) := by
    rw [smul_sub]
    abel
  rw [he]
  exact h₁.trans_eq (by ring)

end MHDFourCusp.MHD.General
end
