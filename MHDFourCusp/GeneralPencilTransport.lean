import MHDFourCusp.GeneralPencilAmbient

/-!
# Transport of the actual trace and pressure rays to the ambient formulation
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Chart Eigen Axis db dy)
open CartesianEnergy (perturbedProblem asDatum)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
    {ε t₀ κ r c k A : ℝ} {a b : Strip.Point 2} {q q₀ : Chart} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

variable {f : Point → Point} {τ : ℝ} {G X A₀ : Icc a b → ℝ}
    {Z : Icc a b → Q} {R : Icc a b → State} {ν : Icc a b → ℝ}

theorem DomainTrace.ambient_trace (h : DomainTrace u q f τ G X Z R A₀)
    (press : S ⊆ Ω) (ε : ℝ) : DomainTrace (ambient press ε u) q f τ G X Z R A₀ :=
  ⟨h.continuous,h.spacing,h.zero,h.inside,h.position,h.packed,h.stateLimit,h.graphLimit,
    h.closure,h.contact⟩

theorem Dynamics.ambient_dynamics (h : Dynamics u q f τ G i ε A) (press : S ⊆ Ω) :
    Dynamics (ambient press ε u) q f τ G i ε A := by
  obtain ⟨X,Z,R,L,v,tr,cont,d,close,sm⟩ := h
  exact ⟨X,Z,R,L,v,tr.ambient_trace press ε,cont,
    ⟨d.jetLimit,d.rate,d.remainder,d.singular,d.finite,d.pole⟩,close,sm⟩

def Trial.ambient_trial (h : Trial u q₀ t₀ i ε ν w) (press : S ⊆ Ω) :
    Trial (ambient press ε u) q₀ t₀ i ε ν w :=
  ⟨h.q,h.F,h.T,h.pos,h.row,h.initial,h.clock,h.positive,h.N,h.order,
    h.sub,h.sides,h.left,h.right,h.area,h.e,h.K,h.W,h.reg,h.scaled,h.lapse,h.cont,
    h.data,h.low,h.cap,h.rate,h.floor,h.curve,h.balls,h.jets,h.paid,h.S,h.upper,h.restart⟩

def Sheet.ambient_sheet (h : Sheet u q₀ t₀ i ε ν) (press : S ⊆ Ω) :
    Sheet (ambient press ε u) q₀ t₀ i ε ν :=
  ⟨h.q,h.F,h.T,h.pos,h.m,h.G,h.B,h.row,h.initial,h.clock,h.last,h.dynamics.ambient_dynamics press⟩

def CenteredPencil.ambient_pencil (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (press : S ⊆ Ω) : CenteredPencil (ambient press ε u) q₀ t₀ i ε κ w a b T Y :=
  ⟨h.p,h.positive,h.small,h.supports,fun z => (h.trial z).ambient_trial press,h.periodic,
    fun z => (h.sheet z).ambient_sheet press,h.stop,h.time,h.chart,h.map,h.center,h.zero,
    h.phase,h.anchor⟩

theorem Source.ambient_source (h : Source u q₀ t₀ ε c k A a b) (press : S ⊆ Ω) :
    Source (ambient press ε u) q₀ t₀ ε c k A a b :=
  ⟨h.smooth,h.field,h.lower,h.curve,h.words⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.DomainTrace.ambient_trace
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Dynamics.ambient_dynamics
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Source.ambient_source
