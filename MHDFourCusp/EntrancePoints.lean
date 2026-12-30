import MHDFourCusp.EntrancePreparation

/-!
# Reaching the physical points of the four pressure charts

In a longitudinal graph a bound on time alone does not give
membership. The inverse characteristic label places the physical
point under the correct plateau.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

def Times (ε : ℝ) (τ : Family → ℝ) (i : Family) := Icc (τ i-1/4) (τ i-3*ε^50/4)

structure EntranceTime (ε : ℝ) (C τ : Family → ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  short : ε^50 < 1/4
  near : ∀ i, |τ i - (timingData i).time ε| ≤ 1/4

theorem before (C : Family → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D r T U τ a x}, Ready ε 1 D r C T U τ a x →
      EntranceTime ε C τ := by
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), ε^50 < 1/4 ∧ PlaneEndpoint.budget C*ε < 1/4 :=
    ((continuousAt_id.pow 50).eventually_lt continuousAt_const (by norm_num)).and
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,Ioc_mem_nhdsGT zero_lt_one]
    with ε he hs D r T U τ a x hg
  exact ⟨hs.1,hs.2,he.1,fun i => (hg.formation.endpoints.close i).time.trans he.2.le⟩

theorem EntranceTime.last (h : EntranceTime ε C τ) (i : Family) :
    τ i-ε^50 ∈ interior (Times ε τ i) := by
  rw [Times,interior_Icc]
  constructor <;> linarith only [h.short,pow_pos h.pos 50]

theorem EntranceTime.control (h : EntranceTime ε C τ) (hs : s ∈ Times ε τ i) :
    s ∈ Ioo ((timingData i).time ε-1) (τ i) ∧ |s-(timingData i).time ε| ≤ 1 := by
  have h₁ := abs_le.mp (h.near i)
  have h₂ := hs.2.trans_lt (sub_lt_self _ (by have := h.pos; positivity))
  refine ⟨⟨by linarith only [hs.1,h₁.1],h₂⟩,abs_le.mpr ?_⟩
  constructor <;> linarith only [hs.1,h₁.1,h₁.2,h₂]

theorem EntranceTime.point (h : EntranceTime ε C τ) (hs : s ∈ Times ε τ i)
    (hρ : ρ < R/4) (hb : |b| ≤ ρ) :
    (s,b) ∈ outgoing (Ioc ((timingData i).time ε-1) (τ i)) R :=
  ⟨Ioo_subset_Ioc_self (h.control hs).1,abs_lt.mp (hb.trans_lt hρ)⟩

theorem Prepared.plateau (h : Prepared N q ε D r R ρ L ζ F p P C T U τ a x d)
    (he : EntranceTime ε C τ) (w : Reference ε 1 R U τ a x i)
    (hs : s ∈ Times ε τ i) (hρ : ρ < R/4) (hb : |b| ≤ ρ) :
    T (w.Φ (s,b)) = τ i := by
  have hy := he.point hs hρ hb
  have ht := (he.control hs).1.2
  have hi := half_sub (w.earlier hy ht)
  have ha := h.ready.attained_in hi
  rw [(w.physical hy ht).1]
  apply h.flat i _ ha.below (he.control hs).2
  rw [ha.inverse]
  exact h.ready.in_principal hi.2

theorem Prepared.inside (h : Prepared N q ε D r R ρ L ζ F p P C T U τ a x d)
    (he : EntranceTime ε C τ) (w : Reference ε 1 R U τ a x i)
    (hs : s ∈ Times ε τ i) (hρ : ρ < R/4) (hb : |b| ≤ ρ) (y : Y 2) :
    0 < clock (w.base (s,b) y) ∧ w.base (s,b) y ∈ openRoof (lowered T (ε^50/2)) ∧
      d.sol =ᶠ[𝓝 (w.base (s,b) y)] planeLift U := by
  have ht : 0 < s :=
    (by norm_num : (0:ℝ) < 73).trans_le ((h.ready.formation.late i).trans (he.control hs).1.1.le)
  have hp := pow_pos he.pos 50
  have hw := h.plateau he w hs hρ hb
  have h₁ : 0 < time 2 (w.base (s,b) y) := by rw [Window.base,time_event]; exact ht
  have hv : w.base (s,b) y ∈ openRoof (lowered T (ε^50/2)) := by
    simp only [openRoof,Cauchy.under,mem_setOf_eq,Cauchy.top,Window.base,time_event,long_event,
      lowered,hw]
    exact ⟨ht.le,by linarith only [hs.2,hp]⟩
  let f := h.ready.formation.regular.development h.ready.formation.safe
  have hx : w.base (s,b) y ∈ f.dom := by
    change w.base (s,b) y ∈ openRoof T
    simp only [openRoof,Cauchy.under,mem_setOf_eq,Cauchy.top,Window.base,time_event,long_event,hw]
    exact ⟨ht.le,(he.control hs).1.2⟩
  exact ⟨h₁,hv,eventually_of_mem (f.nhds_of_pos hx h₁) fun _ hy => (h.plane.greatest f).2 hy⟩

end MHDFourCusp.Terminal
end
