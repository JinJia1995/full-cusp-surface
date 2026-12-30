import MHDFourCusp.EntranceCellRatio

/-!
# A single set of low order constants for all the pressure cells

For each family the parameter B comes from the uniform plane
estimates. The filter bounds now give constants chosen before ε.
The argument applies to every admissible time prefix at once.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet Word)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.PressureWord (state)
open MHD.PressureEnergy.Solution (Bounds)
variable {H K M η B A G : ℝ} {b₀ : Box}

structure Size (i : Family) (ρ L B ε A G : ℝ) : Prop where
  derivative : 0 < A
  compression : 0 < G
  tests : ∀ c : Sample i ρ L B, c.ε = ε →
    (∀ j, ‖PressureWord.gradient (state c.f) c.target j‖ ≤ A) ∧
    ‖quantities (PressureEnergy.Solution.graph c.f id 0) c.target‖ ≤ G

theorem sizes (i : Family) (ρ L B : ℝ) :
    ∃ A G : ℝ, 0 < A ∧ 0 < G ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), Size i ρ L B ε A G := by
  obtain ⟨A,hA,hv⟩ := Sample.gradients (i := i) (ρ := ρ) (L := L) (B := B)
  obtain ⟨G,hG,S,hS,hu⟩ := Sample.uniform_quantities (i := i) (ρ := ρ) (L := L) (B := B)
  refine ⟨A,G,hA,hG,?_⟩
  filter_upwards [hv,hS] with ε he hs
  exact ⟨hA,hG,fun c hc => ⟨he c hc,hu (show c.ε ∈ S by rw [hc]; exact hs)⟩⟩

theorem Size.point (hsize : Size i ρ L B ε A G)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hq : 260 ≤ q) (hB : ∃ Z, Regional.Control ε Z B)
    (hf : L*ε < (fixedSelection i).r)
    (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2)
    (hp : AtPoint q ρ L κ M u w (event s l y)) :
    let f := chart u w ρ
    (∀ j, ‖PressureWord.gradient (state f) (event s l y) j‖ ≤ A) ∧
    ‖quantities (PressureEnergy.Solution.graph f id 0) (event s l y)‖ ≤ G :=
  hsize.tests ⟨ε,D,r,R,F,ζ,N,q,p₀,P,C,τ,a,x,T,U,d,ξ,u,w,t,s,l,y,h,g,hg,hq,hB,hs,hl,
    hp.smooth,hp.gap,hf⟩ rfl

theorem Size.bounds (hsize : Size i ρ L B ε A G)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hq : 260 ≤ q) (hB : ∃ Z, Regional.Control ε Z B)
    (hflat : L*ε < (fixedSelection i).r) (hr : LowRadius i κ H)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) (hf : Fits ε (τ i) δ b₀)
    (c : Cell q ρ L κ M K b₀ u w) :
    let f := chart u w ρ
    PressureWord.Top.Tube b₀ f id rest κ (stateBound i ρ L κ M) A (fraction i * ε) ∧
      Bounds b₀ f id (test δ) δ (fraction i * ε) G := by
  intro f
  have ht (s) (hs : s ∈ Icc b₀.start b₀.stop) : s ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    exact ⟨by linarith only [hf.start,hs.1,h.time.short],hs.2.trans_lt hf.stop⟩
  have hs : b₀.On (fun z =>
      (∀ j, ‖PressureWord.gradient (state f) z j‖ ≤ A) ∧
      ‖quantities (PressureEnergy.Solution.graph f id 0) z‖ ≤ G) := by
    intro s hs z hz
    have hp := c.points s hs z hz
    rw [ClockVariation.space_event] at hp ⊢
    exact hsize.point h g hg hq hB hflat (ht s hs)
      (inner_label g.size.1 (abs_le.mp ((hf.labels hz).trans hw))) _ hp
  obtain ⟨_,_,hl⟩ := c.low hr hd hf
  refine ⟨c.tube_of_bounds
    (fun s ht z hz => (c.points s ht z hz).bound (by omega) (c.clock.upper s ht z hz))
    (fun s ht z hz => (hs s ht z hz).1),
    ⟨hl.test,hl.small,hl.positive,hl.speed,hl.slope,hl.amplitude,hl.growing,?_⟩⟩
  intro s ht z hz
  exact compress (hl.compression s ht z hz).sign (c.strip.smooth s ht z hz).valid.positive
    (hs s ht z hz).2

theorem Size.energy (hsize : Size i ρ L B ε A G)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hq : 260 ≤ q) (hB : ∃ Z, Regional.Control ε Z B)
    (hflat : L*ε < (fixedSelection i).r) (hr : LowRadius i κ H)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) (hf : Fits ε (τ i) δ b₀)
    (c : Cell q ρ L κ M K b₀ u w) :
    Energy b₀ (chart u w ρ) δ κ (fraction i * ε) H (stateBound i ρ L κ M) A G := by
  obtain ⟨ht,hb⟩ := hsize.bounds h g hg hq hB hflat hr hd hw hf c
  exact EntranceCell.energy hr.toRadius h.time.pos rfl hsize.derivative.le ht hb

end MHDFourCusp.Terminal.EntranceCell
end
