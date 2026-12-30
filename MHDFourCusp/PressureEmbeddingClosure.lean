import MHDFourCusp.PressureEmbeddingTrial

/-!
# Simultaneous improvement on a closed pressure strip

Use a first contact for the energy alone. On each preceding interval
the energy gives both weighted products and the drift of the low jets.
Thus one obtains the product hypothesis needed to integrate the
energy inequality on precisely that interval.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set
open PressureRows (Chart)
open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open Top (Tube μ)
open Hierarchy (energy sliceSup)

def highBound (b : Box) (q : Chart) (c₀ M Γ Λ : ℝ) :=
  Time.potential (9/10) (load b M Γ Λ) c₀ (μ b q b.start)

def lowBound (b : Box) (q : Chart) (c₀ C A F : ℝ) :=
  Time.potential (1/2) (factor b C A F) c₀ (μ b q b.start)

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State} {r R D c₀ : ℝ}
  {t A M C L S Γ Λ X Y I : ℝ} {N : ℕ}
  {ν δ c F δ₁ B H P W : ℝ} {K : Set Q}

theorem highBound_nonneg (h : Tube b q cut u r R D c₀)
    (hm : 0 ≤ M) (hg : 0 ≤ Γ) (hl : 0 ≤ Λ) : 0 ≤ highBound b q c₀ M Γ Λ :=
  mul_nonneg (div_nonneg (load_nonneg b hm hg hl) (mul_pos h.rate (by norm_num)).le)
    (Real.rpow_pos_of_pos (h.clock.pos _ (left_mem_Icc.mpr b.time)) _).le

namespace Embeds
variable (e : Embeds b C) (hC : 0 ≤ C) (h : Tube b q cut u r R D c₀)
  (g : Recovery.Bounds q.e u r R δ₁ B H P W K)
  (a : Bounds b q cut ν δ c F) (hn : 16 ≤ N)
  (hc : ∀ y ∈ Icc b.start b.stop, Collar b q N A y)
  (hi : Low b q I b.start)
  (hy : lowBound b q c₀ C A (Hierarchy.constant H P * M) ≤ Y)
  (hl : I + Y ≤ L) (hs : constant b C A (Hierarchy.constant H P * M) L ≤ S)
include e hC h g a hn hc hi hy hl hs

theorem prefix_bounds (ht : t ∈ Icc b.start b.stop)
    (hm : ∀ y ∈ Icc b.start t, energy b q cut ν N y ≤ M) :
    Increment b q Y t ∧ Low b q L t ∧ sliceSup b q N S t := by
  have hd := e.change h g a hC ht hn hc hm hy
  have ho := hd.low hi hl
  have hf := direct_le h g a ht (hm t (right_mem_Icc.mpr ht.1))
  exact ⟨hd,ho,e.slice h ht (hc t ht) hf ho hs⟩

variable (hm : 0 ≤ M) (hΓ : 0 ≤ Γ) (hΛ : 0 ≤ Λ)
  (step : Trial b q cut ν N S M Γ Λ)
  (hx : highBound b q c₀ M Γ Λ ≤ X) (he : energy b q cut ν N b.start + X < M)
include hm hΓ hΛ step hx he

theorem prefix_improve (ht : t ∈ Icc b.start b.stop)
    (hu : ∀ y ∈ Icc b.start t, energy b q cut ν N y ≤ M) :
    Improved b q cut ν N S M L X Y t := by
  have hd : ∀ y ∈ Ico b.start t, ∃ d,
      HasDerivWithinAt (energy b q cut ν N) d (Ici y) y ∧
      d ≤ load b M Γ Λ * μ b q y ^ (-((9:ℝ)/10)) := by
    intro y hy'
    have hj : y ∈ Ico b.start b.stop := ⟨hy'.1,hy'.2.trans_le ht.2⟩
    have ha := e.prefix_bounds hC h g a hn hc hi hy hl hs
      (Ico_subset_Icc_self hj) (fun z hz => hu z ⟨hz.1,hz.2.trans hy'.2.le⟩)
    exact step.bound h hΓ hΛ hj (hu _ (Ico_subset_Icc_self hy')) ha.2.2
  have hp := load_nonneg b hm hΓ hΛ
  have hh := ShortStrip.restrict h.clock ht
  have hr : (9:ℝ)/10 < 1 := by norm_num
  have hv := Time.additive hh hr hp
    ((Hierarchy.energy_cont h ν N).mono (Icc_subset_Icc_right ht.2)) hd
  have hg : energy b q cut ν N t ≤ energy b q cut ν N b.start + X := by
    unfold highBound at hx
    linarith only [hv,(hh.bounds hr hp).1,hx]
  obtain ⟨h₁,h₂,h₃⟩ := e.prefix_bounds hC h g a hn hc hi hy hl hs ht hu
  exact ⟨hg.trans_lt he,hg,h₁,h₂,h₃⟩

/-- The constants X and Y can be any upper bounds for the two
entrance potentials. The theorem requires no trial bound for the
supremum of the low derivatives after the entrance time. -/
theorem improve :
    ∀ t ∈ Icc b.start b.stop, Improved b q cut ν N S M L X Y t := by
  have hv := (Hierarchy.energy_cont h ν N).sub (continuousOn_const (c := M))
  have hX := (highBound_nonneg h hm hΓ hΛ).trans hx
  have hi' : energy b q cut ν N b.start - M < 0 :=
    sub_neg.mpr ((le_add_of_nonneg_right hX).trans_lt he)
  have hh := Continuation.first_contact hv hi' (by
    intro t ht hu
    exact sub_neg.mpr (e.prefix_improve hC h g a hn hc hi hy hl hs hm hΓ hΛ step hx he ht
      (fun y h' => sub_nonpos.mp (hu _ h'))).below)
  intro t ht
  exact e.prefix_improve hC h g a hn hc hi hy hl hs hm hΓ hΛ step hx he ht
    (fun y hy' => (sub_neg.mp (hh y ⟨hy'.1,hy'.2.trans ht.2⟩)).le)

end Embeds
end MHDFourCusp.MHD.PressureWord.Sobolev
end
