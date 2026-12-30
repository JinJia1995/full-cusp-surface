import MHDFourCusp.TiltedJointContinuity

/-!
# The joint prefix estimate in physical units

All the constants on the right are fixed on the entire box. A single
right derivative is used in the charge on every top word. At the
terminal slice only positivity and continuity are needed.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set MeasureTheory
open PressureEnergy (Box Graph event)
open Closing (combinedPotential)

variable (k : Cut)

structure Sources (k : Cut) (x : Point) (m v L₀ c₀ ε c C₉ C₄ D₄ H₉ H₄ H₁ : ℝ) : Prop where
  equation : k.Law x
  back : k.transportPaid m ε C₉ x
  native : k.nativePaid m ε c C₄ x
  normal : ∃ T, k.curlPaid m ε T D₄ x ∧ k.otherPaid m v L₀ c₀ ε T H₉ H₄ H₁ x

def bound (b : Box) (m : ℝ → ℝ) (c₀ M L G₉ G₄ G₁ Λ s : ℝ) :=
  let D := cost M L
  Real.exp (combinedPotential (D*G₉) (D*G₄) (D*G₁) c₀ (m b.start)) *
    (k.energy b m b.start + Λ * (s-b.start))

variable {k} {b : Box} {m : ℝ → ℝ} {s ε M L c P A B K C : ℝ}
  {L₀ c₀ C₉ C₄ D₄ H₉ H₄ H₁ Λ : ℝ}

theorem Regular.prefix_bound (h : k.Regular b) (hc : Time.Clock m b.start b.stop c₀)
    (hp : b.On (fun x => k.Core x (m (x none)) ε M L c P A B K C))
    (hw : b.On (fun x => ∀ α ∈ Hierarchy.lower k.N, Graph.ColumnC1 (k.W α) (k.F x)))
    (hL : 0 ≤ L₀) (hN : Large k.N L₀ c₀)
    (h₉ : 0 ≤ C₉+H₉) (h₄ : 0 ≤ C₄+D₄+H₄) (h₁ : 0 ≤ c*B+H₁) (hΛ : 0 ≤ Λ)
    (hface : ∀ u ∈ Ico b.start b.stop, k.faces b (m u) u ≤ Λ)
    (hsources : ∀ u ∈ Ico b.start b.stop, ∀ v, HasDerivWithinAt m v (Ici u) u →
      v ≤ -c₀ → ∀ z ∈ Icc b.lo b.hi,
        k.Sources (event u z) (m u) v L₀ c₀ ε c C₉ C₄ D₄ H₉ H₄ H₁)
    (hs : s ∈ Icc b.start b.stop) :
    k.energy b m s + (∫ u in b.start..s, b.mass (k.dissipation m c₀) u) ≤
      k.bound b m c₀ M L (C₉+H₉) (C₄+D₄+H₄) (c*B+H₁) Λ s := by
  have hd := h.dissipation_joint hc hp hw
  have hh : b.On (k.AtPoint ε M L) := fun u hu z hz => (hp u hu z hz).point
  refine h.pointwise hc hh (D := fun _ => k.dissipation m c₀) (fun _ _ => hd)
    (fun u hu z hz => (hp u hu z hz).retained_nonneg hc.rate)
    hd.mass_cont h₉ h₄ h₁ hΛ hface ?_ hs
  intro u hu v hv hdv z hz
  have h₀ := hp u (Ico_subset_Icc_self hu) z hz
  dsimp only at h₀
  rw [event_none] at h₀
  obtain ⟨he,hb,hn,T,hy,ho⟩ := hsources u hu v hv hdv z hz
  dsimp only
  rw [dissipation_event]
  exact h₀.signed he hc.rate (by linarith only [hdv]) hL hN hb hn hy ho

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Regular.prefix_bound
