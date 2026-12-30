import MHDFourCusp.HighDelay

/-!
# Excluding labels by the incoming ratio

All first contacts lie in a single sublevel set of the incoming
delay. Outside that set the full unscaled physical differential
has a finite limit. No isolated minimum is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open Top (Tube Cell level μ)
open Hierarchy (direct)
open Sobolev (Embeds path factor)
open scoped ContDiff

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State}
  {r R D c s t A M C L Y : ℝ} {N : ℕ} {β : Word} {z : Space}
open Hierarchy (translate translate_eq in_cell)
open PressureEnergy (line vec)
variable {x : Cell b} {f g v : Cell b → Q} {X : Cell b → ℝ} {K W : Set Q}
variable {d e g₃ : Cell b → Q} {κ j : ℝ}
open Cusp.FullBoundary (Problem Development Greatest)
open PressureRows (db)
variable {P : Problem 2 State} {D₀ : Development P}



variable {H δ : ℝ}

theorem Dynamics.delay_gap (p : Dynamics D₀ b q c Y X f v d e g₃)
    (w : Until b q c Y) (hH : b.stop-b.start ≤ H) (he : 0 ≤ δ)
    (hcost : radius c Y H * (b.stop-b.start) ≤ c*δ) (hx : x ∈ zeros f) :
    delay b q x - sInf (Set.range (delay b q)) ≤ 2*δ := by
  have hw := w.first_delay (p.contact.mp ⟨x,hx⟩) hH he hcost
  have hc : c ≤ slopeAt b q x := (w.speed (t := b.start) ⟨le_rfl,w.before⟩ x).1
  have hr := (abs_le.mp ((w.frozen_slope p.face hH x).trans hcost)).2
  have ha := mul_le_mul_of_nonneg_right hc he
  change (f x).2.1.1 = 0 at hx
  have hd : delay b q x ≤ b.stop-b.start+δ := by
    exact (div_le_iff₀ (w.spacing.speed.trans_le hc)).mpr (by linarith only [hr,hx,ha])
  linarith only [hd,(abs_le.mp hw).1]

theorem Dynamics.regular_by_delay (p : Dynamics D₀ b q c Y X f v d e g₃)
    (w : Until b q c Y) (hH : b.stop-b.start ≤ H) (he : 0 ≤ δ)
    (hcost : radius c Y H * (b.stop-b.start) ≤ c*δ)
    (hx : 2*δ < delay b q x - sInf (Set.range (delay b q))) :
    ∃ A, Tendsto (matrix D₀ q x) (𝓝[<] b.stop) (𝓝 A) :=
  p.regular x (fun hz => (not_le.mpr hx) (p.delay_gap w hH he hcost hz))

end MHDFourCusp.MHD.PressureWord.TerminalTrace
end

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.CartesianEnergy (bottom top)
open LowerMatrix (normalized)
open ClockVariation (fraction)
open TerminalTrace (through)


open ClockVariation (fraction_pos)
open TerminalTrace (delay Dynamics matrix)
open FullBoundary
variable {ε κ Y : ℝ} {i : Family} {B b : Box} {f g : PressureRows.Chart}
  {P : Problem 2 State} {D₀ : Development P}
  {X : Top.Cell b → ℝ} {F v d e g₃ : Top.Cell b → Q}

theorem LastStrip.exclude (p : LastStrip i ε κ (Y/ε) P B f b g)
    (he : 0 < ε) (hy : 0 < Y) (hs : Strip B f id)
    (hμ : Top.μ B f B.start ≤ (51/50)*i.k*ε^51)
    (dyn : TerminalTrace.Dynamics D₀ b g (fraction i*ε) (Y/ε) X F v d e g₃) (x : Top.Cell b)
    (hx : 2*(delayCost i Y * ε^72 * Real.sqrt ε) <
      delay b g x - sInf (Set.range (delay B f))) :
    ∃ A, Tendsto (TerminalTrace.matrix D₀ g x) (𝓝[<] b.stop) (𝓝 A) := by
  have hc := fraction_pos i
  have ht := p.duration he hs hμ
  have len : b.stop-b.start ≤ 2*ε^50 := by linarith only [ht,pow_pos he 50]
  rw [← p.agrees.delay_range] at hx
  refine dyn.regular_by_delay p.regular len ?_ ?_ hx
  · unfold delayCost
    positivity
  rw [trace_radius_eq i Y he,Real.sqrt_mul (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left len (by positivity))
  unfold delayCost
  apply le_of_eq
  field_simp
  ring

end MHDFourCusp.Terminal.EntranceCell
end
