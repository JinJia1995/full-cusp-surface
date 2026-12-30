import MHDFourCusp.ClockVariationResult

/-!
# Periodic representatives on the incoming pressure cell

The existing development is periodic on its domain. The pressure
inverse is only specified for times and labels in the incoming
strip. Extend each on the complement of its invariant set. These
extensions agree with the original germs at every point used below.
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


open MHD.PressureRows (label forward Eigen)

def physical (u : Development (perturbedProblem ε ξ)) (z : Space 2) : State := by
  classical exact if z ∈ u.dom then u.sol z else rest

def position (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) (ρ : ℝ) (z : Space 2) : ℝ := by
  classical exact if time 2 z ∈ interior (Times ε τ i) ∧ |label z| < ρ/2
    then actualPosition u w ρ z else label z

def branch (i : Family) (ε : ℝ) := (fixedSelection i).e.scaled ε

def chart (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) (ρ : ℝ) : PressureRows.Chart :=
  ⟨physical u,position u w ρ,branch i ε⟩

theorem signed (i : Family) (he : 0 < ε) : (branch i ε).ℓ = row (denom i ε) :=
  ((fixedSelection i).branch.scale he.ne').signed

theorem on_domain (u : Development (perturbedProblem ε ξ)) {z : Space 2}
    (hz : z ∈ u.dom) : physical u z = u.sol z := by
  simp only [physical,if_pos hz]

theorem physical_germ (u : Development (perturbedProblem ε ξ)) {z : Space 2}
    (hz : z ∈ u.dom) (ht : 0 < time 2 z) : physical u =ᶠ[𝓝 z] u.sol := by
  filter_upwards [u.nhds_of_pos hz ht] with p hp
  exact on_domain u hp

theorem physical_periodic (u : Development (perturbedProblem ε ξ)) (j : Fin 2) (z : Space 2) :
    physical u (Cauchy.shift j z) = physical u z := by
  have hp : Cauchy.shift j z ∈ u.dom ↔ z ∈ u.dom := u.periodic j z
  by_cases h : z ∈ u.dom
  · rw [on_domain u (hp.mpr h),on_domain u h]
    exact u.shift j z h
  simp only [physical,if_neg (mt hp.mp h),if_neg h]

theorem position_germ (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i)
    (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    position u w ρ =ᶠ[𝓝 (event s l y)] actualPosition u w ρ := by
  have ht : ∀ᶠ p in 𝓝 (event s l y), time 2 p ∈ interior (Times ε τ i) :=
    (time 2).continuous.continuousAt.eventually
      (isOpen_interior.mem_nhds (by rw [time_event]; exact hs))
  have hb : ∀ᶠ p in 𝓝 (event s l y), |label p| < ρ/2 :=
    label.continuous.abs.continuousAt.eventually_lt continuousAt_const
      (by rw [label,long_event]; exact hl)
  filter_upwards [ht.and hb] with p hp
  simp only [position,if_pos hp]

theorem position_periodic (g : EntranceStrip N q ρ u d w t) (j : Fin 2) (z : Space 2) :
    position u w ρ (Cauchy.shift j z) = position u w ρ z := by
  rw [← event_coordinates z]
  generalize (time 2) z = s
  generalize (Cartesian.longitudinal 2) z = l
  generalize FullAtlas.transverse z = y
  rw [← turn_event]
  have he (v : Y 2) : (time 2 (event s l v) ∈ interior (Times ε τ i) ∧
      |label (event s l v)| < ρ/2) ↔ (s ∈ interior (Times ε τ i) ∧ |l| < ρ/2) := by
    rw [time_event,label,long_event]
  by_cases h : s ∈ interior (Times ε τ i) ∧ |l| < ρ/2
  · rw [position,position,if_pos ((he _).mpr h),if_pos ((he _).mpr h)]
    exact (g.periodic h.1 h.2 y j).1
  rw [position,position,if_neg (mt (he _).mp h),if_neg (mt (he _).mp h),
    label,long_event,long_event]

theorem periods {b : Box} (g : EntranceStrip N q ρ u d w t) (hf : Fits ε (τ i) δ b) :
    (∀ j, Function.Periodic (chart u w ρ).u (b.shift j)) ∧
    (∀ j, Function.Periodic (chart u w ρ).Φ (b.shift j)) := by
  have shift (j : Fin 2) : b.shift j = (2*Real.pi) • PressureEnergy.vec (.y j) := by
    simp [Box.shift,hf.left,hf.right]
  constructor
  · intro j z
    rw [shift]
    exact physical_periodic u j z
  · intro j z
    rw [shift]
    exact position_periodic g j z

/-! Both the equation and the solenoidal constraint are local. -/

theorem solves_germ {z : Space 2} {V W : Divergence.Field}
    (he : V =ᶠ[𝓝 z] W) (h : ∀ᶠ p in 𝓝 z, Divergence.SolvesAt W p) :
    ∀ᶠ p in 𝓝 z, Divergence.SolvesAt V p := by
  filter_upwards [he.eventuallyEq_nhds,h] with p hp hq
  have hd : Divergence.spatial V p = Divergence.spatial W p :=
    funext fun _ => DFunLike.congr_fun (hp.fderiv_eq (𝕜 := ℝ)) _
  simpa only [Divergence.SolvesAt,hd,hp.eq_of_nhds,
    hp.fderiv_eq (𝕜 := ℝ)] using hq

theorem div_germ {z : Space 2} {V W : Divergence.Field}
    (he : V =ᶠ[𝓝 z] W) : Divergence.divB V z = Divergence.divB W z := by
  apply Finset.sum_congr rfl
  intro j _
  have hf : Divergence.field V (mag j) =ᶠ[𝓝 z] Divergence.field W (mag j) :=
    he.mono fun p hp => congrFun hp (mag j)
  exact DFunLike.congr_fun (hf.fderiv_eq (𝕜 := ℝ)) _

theorem jet_germ {z : Space 2} {V W : Divergence.Field}
    (he : V =ᶠ[𝓝 z] W) : jetAt V z = jetAt W z :=
  Prod.ext he.eq_of_nhds (he.fderiv_eq (𝕜 := ℝ))

/-- A local inverse built from the extended physical state and a
rescaled row has the prescribed position as its germ. -/
theorem inverse_germ {z : Space 2} {V W : Divergence.Field} {φ ψ : Divergence.Scalar}
    {e f : Eigen} {c : ℝ}
    (h₁ : (PressureRows.Chart.mk V φ e).Patch c z) (h₂ : (PressureRows.Chart.mk W ψ f).Patch c z)
    (he : V =ᶠ[𝓝 z] W) (hr : e.ℓ = f.ℓ) :
    φ =ᶠ[𝓝 (forward V e.ℓ c z)] ψ := by
  let a : PressureRows.Chart := ⟨V,φ,e⟩
  let b : PressureRows.Chart := ⟨W,ψ,f⟩
  have hg : Tendsto a.graph (𝓝 (forward V e.ℓ c z)) (𝓝 z) := by
    have ha : ContinuousAt a.graph (forward V e.ℓ c z) := h₁.valid.graph_smooth.continuousAt
    simpa only [ContinuousAt,show a.graph (forward V e.ℓ c z) = z from h₁.center] using ha
  filter_upwards [hg.eventually h₂.left,hg.eventually he,h₁.right] with p hp hq ht
  have hh : forward W f.ℓ c (a.graph p) = p := by
    rw [forward,← hq,← hr]
    exact ht
  have hx : b.graph p = a.graph p := by
    change b.graph (forward W f.ℓ c (a.graph p)) = a.graph p at hp
    rwa [hh] at hp
  exact (a.graph_label p).symm.trans ((congrArg label hx.symm).trans (b.graph_label p))

end MHDFourCusp.Terminal.EntranceCell
end
