import MHDFourCusp.EntranceCellDifference

/-!
# A physical point in the incoming strip

The filter below ranges over amplitudes, developments, times and
labels simultaneously. The three constants ρ, L, B are the pressure
radius, the plane error constant and the constant in the original
plane estimates. They are fixed before the amplitude.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db dy HasD)
open MHD.CartesianEnergy (perturbedProblem)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}

structure Sample (i : Family) (ρ L B : ℝ) where
  ε : ℝ
  D₀ : ℝ
  r : ℝ
  R : ℝ
  F : ℝ
  ζ : ℝ
  N : ℕ
  q : ℕ
  p₀ : ℕ
  P : ℕ
  C : Family → ℝ
  τ : Family → ℝ
  a : Family → ℝ
  x : Family → ℝ
  T : ℝ → ℝ
  U : PlaneRays.Profile
  d : Development (planeProblem ε)
  ξ : PressureEnergy.Space → State
  u : Development (perturbedProblem ε ξ)
  w : Reference ε 1 R U τ a x i
  t : Selection i (w.ch.state (τ i,a i)) (denom i ε)
  s : ℝ
  l : ℝ
  y : Y 2
  h : FourEntrances N q ε D₀ r R ρ L ζ F p₀ P C T U τ a x d
  g : EntranceStrip N q ρ u d w t
  hg : PlaneGap ε 1 R ρ L U τ a x i w
  gain : 260 ≤ q
  ctrl : ∃ K, Regional.Control ε K B
  hs : s ∈ interior (Times ε τ i)
  hl : |l| < ρ/2
  point : PressureWord.Smooth (chart u w ρ) (event s l y)
  gap : (chart u w ρ).WithGap w.origin ((chart u w ρ).graph (event s l y)) (fixedSelection i).δ
  flat : L*ε < (fixedSelection i).r

namespace Sample
variable (c : Sample i ρ L B)

def incoming (i : Family) (ρ L B : ℝ) : Filter (Sample i ρ L B) :=
  comap ε (𝓝[>] (0:ℝ))

theorem amplitude : Tendsto ε (incoming i ρ L B) (𝓝 0) :=
  (tendsto_comap.mono_right nhdsWithin_le_nhds)

theorem pos : 0 < c.ε := c.h.time.pos
theorem small : c.ε ≤ 1 := c.h.time.small

def b := oldLabel c.u c.w ρ c.s c.l c.y
def v := (c.s,c.b)
def p := event c.s c.b c.y
def z := c.w.base c.v c.y
def target := event c.s c.l c.y
def G (p : Space 2) := p + (c.w.Φ (planeProj p) - PressureRows.label p) • db

theorem time : c.s ∈ Times c.ε c.τ i := interior_subset c.hs
theorem label : |c.b| < ρ := (c.g.old c.time c.hl.le c.y).1

def start := (Linearized.timingData i).time c.ε - 1

theorem interior_time : c.s ∈ Ioo c.start (c.τ i) := c.g.incoming _ c.time

theorem box : c.v ∈ outgoing (Ioc c.start (c.τ i)) c.R := c.g.box c.time c.label.le

theorem inside : outgoing (Ioc c.start (c.τ i)) c.R ∈ 𝓝 c.v :=
  prod_mem_nhds (Ioc_mem_nhds c.interior_time.1 c.interior_time.2)
    (isOpen_Ioo.mem_nhds c.box.2)

theorem smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PlaneEquations.Point → E} (h : ContDiffOn ℝ ∞ f (outgoing (Ioc c.start (c.τ i)) c.R)) :
    DifferentiableAt ℝ f c.v :=
  (h.differentiableOn (by simp) _ c.box).differentiableAt c.inside

theorem J_bounds : 0 < c.w.J c.v ∧ c.w.J c.v ≤ price i ρ :=
  c.hg.price_bound c.h.time c.time c.label.le

theorem accuracy : Accuracy c.ε 1 c.R L c.U c.τ c.a c.x i c.w c.v := c.hg.all _ c.box
theorem close : CloseAt c.u c.d c.w c.v c.y c.N c.q :=
  (c.g.points _ c.time _ c.label.le c.y).toCloseAt

theorem plane : ContDiffAt ℝ ∞ c.d.sol c.z ∧
    ∀ᶠ z in 𝓝 c.z, Divergence.SolvesAt c.d.sol z :=
  Reference.smooth_physical c.h.ready c.h.plane c.w c.box c.interior_time.2 c.y

@[simp] theorem proj : planeProj c.p = c.v := planeProj_event _ _ _

theorem G_base (p : Space 2) : c.G p = c.w.base (planeProj p) (FullAtlas.transverse p) := by
  unfold G Window.base
  conv_lhs => lhs; rw [← event_coordinates p]
  change event _ _ _ + (c.w.Φ (planeProj p) - PressureRows.label p) • db =
    event (Cartesian.time 2 p) _ _
  unfold event PressureRows.label db Divergence.dx
  module

theorem G_point : c.G c.p = c.z := by
  rw [G_base,proj]
  simp only [p,transverse_event]
  rfl

theorem G_D (a : Space 2) : HasD c.p a c.G
    (a + (PressureRows.D (planeProj a) c.w.Φ c.v - PressureRows.label a) • db) := by
  let f : PressureRows.Chart := ⟨c.d.sol,c.w.Φ ∘ planeProj,c.t.e⟩
  have hd : DifferentiableAt ℝ c.w.Φ (planeProj c.p) := by
    rw [proj]
    exact c.smooth c.w.smooth_Φ
  have he := PressureRows.Chart.graph_D (g := f) (hd.comp c.p planeProj.differentiableAt) a
  apply he.change
  have hf : PressureRows.D a f.Φ c.p = PressureRows.D (planeProj a) c.w.Φ c.v := by
    change fderiv ℝ (c.w.Φ ∘ planeProj) c.p a = _
    rw [fderiv_comp c.p hd planeProj.differentiableAt,planeProj.fderiv,
      ContinuousLinearMap.comp_apply,proj]
    rfl
  rw [hf]

theorem old_jet :
    ∀ᶠ z in 𝓝 c.p, weighted (c.w.J (planeProj z)) (jetAt c.d.sol (c.G z)) =
      c.w.spatial (planeProj z) := by
  have ht : Tendsto planeProj (𝓝 c.p) (𝓝 c.v) := by
    rw [← c.proj]
    exact planeProj.continuous.continuousAt
  have hh : ∀ᶠ q in 𝓝 c.v, q.1 < c.τ i :=
    continuousAt_fst.eventually (gt_mem_nhds c.interior_time.2)
  filter_upwards [ht.eventually (eventually_mem_set.mpr c.inside),ht.eventually hh] with z hz ht'
  rw [G_base]
  exact Reference.weighted_eq c.h.ready c.h.plane c.w hz ht' _

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
