import MHDFourCusp.GeneralIncomingSelection
import MHDFourCusp.GeneralCoreFamily

/-!
# One compact family of incoming charts, complete first slices and compatible open balls
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open CartesianEnergy
open scoped ContDiff
open Cusp.FullBoundary
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {b : I → ℝ} {φ : I → ℝ → State} {a τ : I → Family → ℝ} {D : ℝ}

open General.Entry.Sample (Atlas atlas_exists Levels)
open PressureWord.Top.Joint.EntryEnergy (FamilyBounds Measurements Realizes uniform_costs)
open PressureWord.Top.Joint.Fiber (PencilBounds)
variable {d : PlaneBounds} {B J B₁ J₁ w₁ P₀ ρ σ : ℝ}
  {s : Atlas d B₁ J₁ P₀} {m N k M q : ℕ}

theorem incoming_family (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
    (hm : ∀ i, InitialTest (background (b i)) (φ i) (a i) (τ i))
    (hf : ∀ n, Continuous (jet (fun i => (hm i).profile) n))
    (hs : ∀ i y, D < |y| → φ i y = 0) (hm₀ : 16 ≤ m) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ q₀ : ℕ, m+11 ≤ N₀ ∧ 717 ≤ q₀ ∧
    ∀ N ≥ N₀, ∀ q ≥ q₀, ∃ M > (0:ℝ), ∃ H > (0:ℝ), ∃ n : ℕ, ∃ F > (0:ℝ),
    ∃ p P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, Slab.Safe ρ ∧
    ∃ C : Set (PencilBounds × IncomingBounds), C.Finite ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ∃ t y x l R G U T V, ∃ v₀ : FamilyBounds (b i),
      let d₀ := timingData (hb i) (hm i)
      PlaneResult (b i) (φ i) ε ρ d d₀ t y x l R G U ∧
      General.Reference N n (b i) (φ i) ε M H d t G T V ∧ 2*ε^50 < l ∧
      IncomingChoice C v₀ m ε ∧
      SliceWitnessBall v₀ t x l (m+7) N q ε F p P (φ i) ρ d.W G V := by
  obtain ⟨d,ρ₀,pos,low⟩ := paired_ball_family hb hc hm hf hs
  obtain ⟨B₁,hB₁,J₁,hJ₁,w₁,_,high⟩ := low 13 14 717 (by decide) (by decide) (by decide)
  obtain ⟨P₀,⟨s⟩⟩ := atlas_exists d hB₁ hJ₁
  obtain ⟨L,levels⟩ := s.levels (m := m+7) (by omega)
  have nested := levels.nested
  obtain ⟨B,_,J,hJ,w,_,get⟩ := high (2*L+7) (by omega)
  obtain ⟨r,σ,hσ,go⟩ := pick_width hJ hJ₁ get
  let k := 2*L+8
  refine ⟨d,ρ₀,pos,k+4,51*k+3,by omega,by omega,?_⟩
  intro N hN q hq
  have floor : 717 ≤ q := by omega
  obtain ⟨M,hM,H,hH,n,F,hF,p,P,hP,run⟩ := go N q (by omega) floor
  refine ⟨M,hM,H,hH,n,F,hF,p,P,hP,?_⟩
  intro ρ hρ
  obtain ⟨safe,ev⟩ := run ρ hρ
  refine ⟨safe,?_⟩

  let Z := fun i b (_ : ℝ) ε => SurfaceReady i b ρ d.W ε ∧ NearReady i b ρ d.W ε
  have tests (i b r) (_hr : 0 < r) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Z i b r ε :=
    (surface_ready i b hρ.1 d.positive.2.2.1).and (near_ready i b hρ.1 d.positive.2.2.1)
  obtain ⟨δ,⟨a₁⟩,hd⟩ := ((uniform_costs levels B hJ hρ.1 safe (le_refl k)
    (le_refl (2*L+7)) hq).and (Ioo_mem_nhdsGT (half_pos hσ))).exists
  obtain ⟨data⟩ := a₁.measure hJ (by omega) (by omega) (by omega)
  obtain ⟨C,hC,live⟩ := data.choose_incoming (j := m) (by omega) tests
  refine ⟨C,hC,?_⟩
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), 2*ε^50 < d.s :=
    (show ContinuousAt (fun e : ℝ => 2*e^50) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using d.positive.2.1)
  have support (i) : ∀ y, d.D < |y| → φ i y = 0 := by
    obtain ⟨_,sample⟩ := ev.exists
    obtain ⟨_,_,_,_,_,_,_,_,_,_,plane,_⟩ := sample i
    exact plane.support
  obtain ⟨A,hA,away⟩ := away_reference hb hc hm hf d support 18
  filter_upwards [ev,live,away,exterior_ready hρ.1 safe H A,small.filter_mono nhdsWithin_le_nhds]
    with ε results fees far ready tiny
  intro i
  obtain ⟨t,y,x,l,R,G,U,T,V,z,plane,ref,hl,gate,_,ball⟩ := results i
  obtain ⟨v₀,price,pick,paid⟩ := fees _ (hb i)
  obtain ⟨j,eq⟩ := plane.envelope.minimum.2
  have long := tiny.trans ((plane.range j).1.trans_eq eq.symm)
  have measured := ball.measure gate plane (by omega) hN floor paid hd.2
  have witness := measured.witness plane ref hH (by omega) (hb i) hρ.1 safe tiny
    (fun j => (price j).1)
  have bounds : AwayBounds ε A x G V := fun z hz out k hk =>
    far i ρ t y x l R G U plane T V ref.regular z (ref.present z hz) hz out k (by omega)
  exact ⟨t,y,x,l,R,G,U,T,V,v₀,plane,ref,long,pick,
    witness.first_slice plane ref (ready _ (hb i)) (fun j => (price j).2) hA.le bounds hl (by omega)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.incoming_family
