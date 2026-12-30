import MHDFourCusp.LowerMatrixRegular

/-!
# How long can a regular pressure chart stay in the given tube?

At the entrance we choose one minimizer of the spacing, with no
uniqueness assumption. Along that fixed label the unscaled spacing
decreases at rate at least 49 k ε / 50. Its positivity therefore
limits the length of every regular continuation in this tube.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}

variable {E D₁ : ℝ}

open MHD.PressureWord.LowerMatrix
variable {f : PressureRows.Chart} {v : ℝ → ℝ} {D₂ c : ℝ}


structure PressureTrace (i : Family) (B : Box) (f : PressureRows.Chart) (ε R A : ℝ) : Prop
    extends NormalFace B f ε R A where
  floor : Face B f (lower i)
  low : ∃ z ∈ Icc B.lo B.hi,
    f.J (PressureEnergy.event B.start z) ≤ (51/50)*i.k*ε^51

structure MatchesFace (B : Box) (f : PressureRows.Chart) (b : Box)
    (g : PressureRows.Chart) : Prop where
  time : b.start = B.start
  cell : Icc b.lo b.hi = Icc B.lo B.hi
  state_germ : ∀ z ∈ Icc B.lo B.hi,
    state g =ᶠ[𝓝 (PressureEnergy.event B.start z)] state f

variable {b : Box} {g : PressureRows.Chart}

theorem PressureTrace.transfer (h : PressureTrace i B f ε R A) (m : MatchesFace B f b g) :
    PressureTrace i b g ε R A := by
  have eq (z) (hz : z ∈ Icc B.lo B.hi) :
      g.J (PressureEnergy.event B.start z) = f.J (PressureEnergy.event B.start z) :=
    congrArg (fun v : Q => v.2.1.1) (m.state_germ z hz).eq_of_nhds
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [m.cell,m.time]
    intro z hz
    rw [(m.state_germ z hz).eq_of_nhds]
    exact h.state_bound z hz
  · rw [m.cell,m.time]
    intro z hz j
    have he : (normalized ε ∘ state g) =ᶠ[𝓝 (PressureEnergy.event B.start z)]
        (normalized ε ∘ state f) :=
      (m.state_germ z hz).fun_comp (normalized ε)
    rw [PressureWord.gradient,step,Chain.directional,he.fderiv_eq]
    exact h.derivative z hz j
  · unfold Face
    rw [m.cell,m.time]
    intro z hz
    rw [eq z hz]
    exact h.floor z hz
  rw [m.cell,m.time]
  obtain ⟨z,hz,hs⟩ := h.low
  exact ⟨z,hz,(eq z hz).le.trans hs⟩

open MHD.PressureEnergy (vec)

theorem PressureTrace.duration (h : PressureTrace i B f ε R A)
    (ht : Tube B f v rest κ R D (fraction i * ε)) (he : 0 < ε) :
    B.stop-B.start < (51/49)*ε^50 := by
  obtain ⟨z,hz,hh⟩ := h.low
  rcases B.time.eq_or_lt with hu|hu
  · rw [hu,sub_self]
    positivity
  have hd (s) (hs : s ∈ Icc B.start B.stop) :
      HasDerivAt (fun t => f.J (PressureEnergy.event t z))
        (Top.dJ f (PressureEnergy.event s z) .t) s := by
    have hv : HasDerivAt (fun t => PressureEnergy.event t z) (vec .t) s := by
      simpa only [one_smul] using
        ((hasDerivAt_id' s).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
    have hf := ((ht.smooth s hs z hz).valid.J_D 0).diff
    rw [Top.dJ,PressureEnergy.partial_eq hf]
    exact hf.hasFDerivAt.comp_hasDerivAt s hv
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope _ _ hu
    (HasDerivAt.continuousOn hd) (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hn := ht.falls s ⟨hs.1.le,hs.2.le⟩ z hz
  have hi := (div_le_iff₀ (sub_pos.mpr hu)).mp (hs'.symm.le.trans (le_neg.mp hn))
  have h₀ := (ht.smooth _ (right_mem_Icc.mpr B.time) z hz).valid.positive
  apply lt_of_mul_lt_mul_left _ ht.rate.le
  unfold fraction at *
  linarith only [hh,hi,h₀]

theorem tiny_shift (i : Family) (L ρ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Leading.shift i L ρ * ε ≤ i.k/50 := by
  apply eventually_nhdsWithin_of_eventually_nhds
  exact ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using div_pos i.k_pos (show 0 < (50:ℝ) by norm_num))).mono fun _ h => h.le

end MHDFourCusp.Terminal.EntranceCell
end
