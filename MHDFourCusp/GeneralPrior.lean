import MHDFourCusp.GeneralSlice
import MHDFourCusp.GeneralRegionalCosts

/-!
# Prior estimates along actual weak rays

The flow on a track already lies in the compact state set K. The
radius r in the strict tests is only a bound used by the continuity
argument. Quantitative state variation will follow by integrating
along a track through each target.
-/

set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace MHDFourCusp.MHD.General.Slice
open Filter Set Topology Wall Bootstrap
open PlaneFlow (Below)
open PlaneRays (Background Entrance Matches Profile Track X α event tracks)
open WeakEstimate (RawPrior RawStrip Covered)
open scoped ContDiff

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {φ : ℝ → State}
    {b τ I A δ ε B L r : ℝ} {N n : ℕ} {z : Point} {P : Track} {i : Family}

variable (s : Slice T K U b φ N n τ I A δ ε)
include s

theorem regular (hz : Below T z) : SmoothAt U (X U) (α U) z :=
  ⟨Entry.regular s.bg hz,fun i => (s.bg.inverse i hz).1.continuousAt,
    fun i => ((s.bg.velocity i).travel hz).smooth,fun i => s.bg.event_end i hz⟩

theorem prior (m : Matches U τ A δ z P) (hz : Below T z)
    (hl : z.1-τ ≤ L/ε) (early : Earlier U N n τ r A B ε z) :
    RawPrior P U b K N n I B L A δ ε := by
  have hk (t) (ht : t ∈ Icc P.a P.b) (he : t < P.b) :
      Strict U (X U) (α U) N n r A B ε (P.z t) := by
    have hh : P.z t ∈ past τ z := by
      rw [m.path]
      exact ⟨s.bg.event_cone _ hz (m.time s.entry ht),m.start.ge.trans ht.1⟩
    exact early _ hh (he.trans_eq m.stop)
  refine ⟨m.flow s.bg s.entry hz,by rw [m.start,m.stop]; exact hl,m.width,m.margin,?_,?_,?_⟩
  · have ht := left_mem_Icc.mpr P.order
    have hu := m.below s.bg s.entry hz ht
    intro k h₀ d hd
    cases k with
    | none =>
      exact s.outside _ hu m.start ((exterior_eq m ht).mp h₀) _ _ hd
    | some i =>
      rw [value_eq m]
      exact s.weak _ hu m.start _ ((strip_eq m ht).mp h₀).2 _ h₀.2.1.symm d hd
  · intro t ht he j d hd
    exact ((hk t ht.1 he).outside ((exterior_eq m ht.1).mp ht) j d hd).le
  · intro i t ht he
    rw [m.chart,q_eq m]
    exact ((hk t ht.1 he).inside i ((strip_eq m ht.1).mp ht).2).raw

theorem path (hz : Below T z) (ht : τ ≤ z.1) : ∃ P, Matches U τ A δ z P := by
  rcases le_total A |α U .leftFast z| with hl|hl
  · obtain ⟨P,hP,_⟩ := s.bg.track s.entry hz ht hl
    exact ⟨P,hP⟩
  obtain ⟨P,hP,_⟩ := s.bg.foreign s.entry hz ht hl
    (by decide : Family.rightFast ≠ .leftFast)
  exact ⟨P,hP⟩

theorem weak_at (hz : Below T z) (ht : τ ≤ z.1)
    (hl : z.1-τ ≤ L/ε) (early : Earlier U N n τ r A B ε z)
    (hw : ∀ (b : ℝ) (U : Profile) (R : Set Track),
      2 ≤ n → Covered R → (∀ P ∈ R, RawPrior P U b K N n I B L A δ ε) →
      ∀ m ≤ N, ∀ P ∈ R, ∀ k, P.b ∈ P.region k → |P.value mhd U m k P.b| < B*ε^n)
    (hn : 2 ≤ n) :
    (Exterior (α U) A z → ∀ j d, d ≤ N → |spatial mhd j d U z| < B*ε^n) ∧
    (∀ i, |α U i z| ≤ A → ∀ j, j ≠ i → ∀ d ≤ N, |W U (X U) (α U) i j d z| < B*ε^n) := by
  have h := hw b U _ hn (s.bg.covered s.entry hz ht) (fun _ m => s.prior m hz hl early)
  constructor
  · intro ext j d hd
    obtain ⟨P,m,hj⟩ := s.bg.track s.entry hz ht (ext j)
    change Matches U τ A δ z P at m
    have ho := h d hd P m none ((m.exterior s.bg hz).mpr ext)
    simpa only [Ray.value,hj,m.endpoint s.bg hz] using ho
  · intro i ha j hj d hd
    obtain ⟨P,m,heq,hend⟩ := s.bg.foreign s.entry hz ht ha hj
    change Matches U τ A δ z P at m
    have new := h d hd P m (some i) hend
    rwa [value_eq m,m.endpoint s.bg hz,heq] at new

end MHDFourCusp.MHD.General.Slice
end
