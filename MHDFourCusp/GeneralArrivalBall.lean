import MHDFourCusp.GeneralArrivalMaximal

/-!
# A common compact-family threshold for the full Hilbert ball
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
open CartesianEnergy.FiniteLimit (lowerDomain trace_box future along value words_regular finite_sub)
open PressureWord (step)
open PressureWord.Ordinary (all uniform_words)

open CartesianEnergy.FiniteLimit (finer)
open CartesianEnergy.Sobolev (H words embed representative regularize regular_smooth
  regular_periods ball_data open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ}

def FullBall (N q P : ℕ) (ε β : ℝ) (φ : ℝ → State)
    (ρ : ℝ) (G : ℝ → ℝ) (U : PlaneRays.Profile) : Prop :=
  IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
  ∀ X ∈ Metric.ball (0 : H N) (ε^P),
    let ξ := representative (embed N X)
    ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∀ S : Set State, IsOpen S → S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
      ∃ v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ)),
        Classical (N-4) q ε β φ ξ ρ G U v

theorem Stable.full_ball (h : Stable N q ε F p P β φ ρ G U)
    (ref : General.Reference N n β φ ε B L d τ G T U) (hL : 0 ≤ L) (hN : 5 ≤ N)
    (hβ : β ∈ fields) (hφ : PlaneProfile φ) (env : Envelope t x l r A G) (hl : ε^50 < l)
    (hρ : 0 < ρ) (safe : Slab.Safe ρ) :
    FullBall N q P ε β φ ρ G U := by
  obtain ⟨op,zero,_⟩ := open_ball (N := N) (by omega) ref.amplitude.1 P
  refine ⟨op,zero,?_⟩
  intro X hX ξ
  obtain ⟨sm,loop,hd,η,initial,all⟩ := approximate (by omega) ref.amplitude.1 hX
  have le : (1 : WithTop ℕ∞) ≤ (↑(N-2) : WithTop ℕ∞) := by
    exact_mod_cast (show 1 ≤ N-2 by omega)
  have div := datum_div hφ β ε (sm.differentiable le) hd
  have hood := (safe.cone hβ).1
  choose u hu using fun j => h (η j) (all j).1 (all j).2.1 (all j).2.2
    _ Metric.isOpen_ball hood.pressure (Subset.refl _)
  refine ⟨sm,loop,hd,?_⟩
  intro W op press sub
  obtain ⟨v,hv,_⟩ := maximal_limit (k := N-4) ref hu hL hN (by omega) hβ
    env.graph.smooth.continuous (lowered_admissible env hl) hρ safe initial div W op press sub
  exact ⟨v,hv⟩

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {b : I → ℝ} {φ : I → ℝ → State} {a τ : I → Family → ℝ} {D : ℝ}

theorem arrival_ball (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
    (hm : ∀ i, InitialTest (background (b i)) (φ i) (a i) (τ i))
    (hf : ∀ n, Continuous (jet (fun i => (hm i).profile) n))
    (hs : ∀ i y, D < |y| → φ i y = 0) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∀ N q : ℕ, 6 ≤ N → 2 ≤ q →
    ∃ M > (0:ℝ), ∃ H > (0:ℝ), ∃ n : ℕ, ∃ P : ℕ, 0 < P ∧
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, Slab.Safe ρ ∧
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ i, ∃ t y x l R G U T V,
      PlaneResult (b i) (φ i) ε ρ d (timingData (hb i) (hm i)) t y x l R G U ∧
      General.Reference N n (b i) (φ i) ε M H d t G T V ∧ ε^50 < l ∧
      FullBall N q P ε (b i) (φ i) ρ G V := by
  obtain ⟨d,r,hr,make⟩ := arrival_family hb hc hm hf hs
  refine ⟨d,r,hr,?_⟩
  intro N q hN hq
  obtain ⟨M,hM,L,hL,n,F,_,p,P,hP,get⟩ := make N q hN hq
  refine ⟨M,hM,L,hL,n,P,hP,?_⟩
  intro ρ hρ
  obtain ⟨safe,δ,hδ,sol⟩ := get ρ hρ
  refine ⟨safe,δ,hδ,?_⟩
  intro ε he i
  obtain ⟨t,y,x,l,R,G,U,T,V,v,ref,hl,st⟩ := sol ε he i
  exact ⟨t,y,x,l,R,G,U,T,V,v,ref,hl,st.full_ball ref hL.le (by omega)
    (hb i) (hm i).profile v.envelope hl hρ.1 safe⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Stable.full_ball
#print axioms MHDFourCusp.MHD.General.Comparison.arrival_ball
