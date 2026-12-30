import MHDFourCusp.HighIncomingFace
import MHDFourCusp.HighRateTube

/-!
# Compression on the initial face of a matching strip

The error in the time derivative on the incoming cell is K ε².
The later trace argument costs at most ε⁵. Their sum is strictly
below ε k/50 for small ε. This provides both strict inequalities
needed for the first contact argument, including at a time where
several transverse labels could first have attained equality.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open MHD.PressureWord.Top (dJ Tube)

variable {ε R ρ L δ κ K M : ℝ} {q : ℕ} {C τ a x : Family → ℝ}
  {U : PlaneRays.Profile} {i : Family}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {B b : Box} {f g : PressureRows.Chart}

theorem InitialRate.transfer (h : InitialRate i B f ε K) (hm : MatchesFace B f b g) :
    InitialRate i b g ε K := by
  have he (z) (hz : z ∈ Icc B.lo B.hi) : g.J =ᶠ[𝓝 (event B.start z)] f.J :=
    (hm.state_germ _ hz).mono (fun _ hh => congrArg (fun q : Q => q.2.1.1) hh)
  constructor
  · rw [hm.time,hm.cell]
    intro z hz
    rw [(he z hz).eq_of_nhds]
    exact h.upper z hz
  rw [hm.time,hm.cell]
  intro z hz
  rw [(jet_congr (he z hz) [none]).eq_of_nhds]
  exact h.derivative z hz

theorem margin (i : Family) (K : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), K*ε^2 + ε^5 < ε*i.k/50 := by
  have hh : ContinuousAt (fun ε : ℝ => K*ε + ε^4) 0 := by fun_prop
  have hv := hh.eventually_lt (continuousAt_const (y := i.k/50))
    (by simpa using div_pos i.k_pos (show (0:ℝ) < 50 by norm_num))
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε he hε
  have h₁ : 0 < ε := hε
  have h₂ : K*ε + ε^4 < i.k/50 := he
  linarith only [mul_lt_mul_of_pos_left h₂ h₁]

theorem InitialRate.strict (h : InitialRate i B f ε K)
    (hs : K*ε^2 + ε^5 < ε*i.k/50)
    {s : ℝ} {z : PressureEnergy.Space} (hz : z ∈ Icc B.lo B.hi)
    (hf : Smooth f (event s z))
    (hd : |jet [none] f.J (event s z) - jet [none] f.J (event B.start z)| ≤ ε^5) :
    -dJ f (event s z) .t ∈ inside (fraction i*ε) := by
  rw [rate_identity hf]
  have hh := abs_le.mp (h.derivative z hz)
  have hu := abs_le.mp hd
  unfold inside fraction
  constructor <;> linarith only [hs,hh.1,hh.2,hu.1,hu.2]

end MHDFourCusp.Terminal.EntranceCell.Compression
end
