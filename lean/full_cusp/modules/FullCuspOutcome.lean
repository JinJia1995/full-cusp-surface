import FullCuspFoliation
import FullCuspRegular
import FullCuspTube

/-!
# Intrinsic statements on the physical field and its incoming graph

The transverse variables are real lifts of a two-dimensional torus.
All derivatives of the physical field below use physical time. The
fixed cone is used only for the development comparison statement.
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullCurrent FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

open FullAtlas Chain Branch StripNorm Asymptotics TerminalUpgrade FullSine
open scoped ContDiff

variable {U : Space 2 → E} {R : Y 2 → ℝ}

/-- There is one and only one singular longitudinal position over each
transverse point, with a nonzero vector coefficient in the trace. -/
def Fiber (Z : Chart U R) (y : Plane) : Prop :=
  (∀ x, PhysicalGradientSingular (clock R) (spatialGradSize U) 0
    (event (R y) x y) ↔ x = Z.location y) ∧
  Z.center y ∈ Ioo (-Z.R) Z.R ∧
  (∀ a ∈ Icc (-Z.R) Z.R, Z.P 1 (R y) y a = 0 ↔ a = Z.center y) ∧
  Z.P 2 (R y) y (Z.center y) = 0 ∧ 0 < Z.P 3 (R y) y (Z.center y) ∧
  Z.Q 1 (R y) y (Z.center y) ≠ 0 ∧
  Tendsto (Z.path y) (𝓝[<] (R y)) (𝓝 (Z.contact y)) ∧
  Tendsto (fun t => ‖directional e (some 0) U (Z.path y t)‖) (𝓝[<] (R y)) atTop ∧
  ∃ H : ℝ → E,
    (∀ᶠ z in 𝓝 (0:ℝ),
      Tendsto (fun t => U (event t (Z.location y+z) y)) (𝓝[<] (R y)) (𝓝 (H z))) ∧
    (fun z => H z - Z.Q 0 (R y) y (Z.center y) -
      signedCbrt z • (signedCbrt (6 / Z.P 3 (R y) y (Z.center y)) •
        Z.Q 1 (R y) y (Z.center y))) =O[𝓝 0] (fun z => |z| ^ (2/3 : ℝ))

/-- A tube of a single positive physical radius for every y.
The curve at its center follows the minimizing label. -/
def Tube (Z : Chart U R) : Prop :=
  ∃ (r α ρ m M L : ℝ) (a X : Plane → ℝ → ℝ),
    0 < r ∧ r < Z.R ∧ 0 < α ∧ 0 < ρ ∧ 0 < m ∧ 0 < M ∧ 0 < L ∧
    ∀ y, X y (R y) = Z.location y ∧
    (∀ t ∈ Icc (R y-α) (R y), ∀ s ∈ Icc (R y-α) (R y), |X y t-X y s| ≤ L*|t-s|) ∧
    CuspBounds (R y-α) (R y) ρ m M (X y)
      (fun t x => directional e (some 0) U (event t x y)) ∧
    Tendsto (fun t => ‖directional e (some 0) U
      (event t (Z.location y) y)‖) (𝓝[<] (R y)) atTop ∧
    (∀ t ∈ Icc (R y-α) (R y), a y t ∈ Ioo (-r) r ∧ X y t = Z.P 0 t y (a y t) ∧
      ∀ x ∈ Icc (-r) r, Z.P 1 t y (a y t) ≤ Z.P 1 t y x ∧
        (Z.P 1 t y x = Z.P 1 t y (a y t) ↔ x = a y t))

/-- This comparison class has a common compact state set and a fixed
upper bound for its propagation speeds. Only the initial restriction of
U enters the comparison problem. -/
def Boundary (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (Ω : Set E) (K : Set E) (ν : ℝ) (Z : Chart U R) : Prop :=
  let P := fixedCone (problem A D Ω U) K ν
  ∃ d : Development P, Greatest d ∧ d.dom = unionDom P ∧
    below R ⊆ d.dom ∧ EqOn d.sol U (below R) ∧ range Z.contact ⊆ frontier d.dom

/-- All conclusions refer to the same solution and the same top.
The time, the amplitude and the location are periodic on the cover. -/
structure Formation (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (Ω : Set E) (f : ℝ → E) (w : ℝ → ℝ) (x₀ : ℝ) (ℓ : E →L[ℝ] ℝ)
    (J : Init E) (K : Set E) (ν C ε : ℝ) (Z : Chart U R) : Prop where
  label : Z.ℓ = ℓ
  reference : Z.ref = f x₀
  solution : Solution A D f J K R U
  lifespan : ∃ t₀, IsLeast (range R) t₀ ∧ ClassicalLifespan per A D Ω t₀ U
  regular : ContDiff ℝ 10 R ∧ ContDiff ℝ 10 Z.center ∧ ContDiff ℝ 10 Z.location
  periodic : ∀ j, Function.Periodic Z.center (per j • (Pi.single j 1 : Plane)) ∧
    Function.Periodic Z.location (per j • (Pi.single j 1 : Plane))
  close : ∀ y, |R y - Plane.T w x₀| + |Z.center y| +
    |Z.location y - (x₀+Plane.T w x₀*w x₀)| ≤ C*ε
  embedded : Topology.IsEmbedding Z.contact
  singular : ∀ p, PhysicalGradientSingular (clock R) (spatialGradSize U) 0 p ↔
    p ∈ range Z.contact
  fiber : ∀ y, Fiber Z y
  tube : Tube Z
  development : Boundary A D Ω K ν Z

variable {K ν C : ℝ}

namespace Foliation
variable (s : Foliation b J K ν C)

def geometry (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) :=
  mkGeometry hτ hT s.narrow tight s.small s.c s.m s.k s.matchData.rad s.matchData.base
    s.matchData.top s.matchData.pos

theorem tube (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) :
    Tube (chart s.covered) := by
  let G := s.geometry hτ hT tight
  have edge := s.matchData.margin G rfl hτ hT s.narrow tight s.small
  have low := g.ref.low
  have hr := g.win.radius
  obtain ⟨α,ρ,m,M,L,hα,hρ,hm,hM,hL,all⟩ :=
    G.uniform_tube s.covered (by positivity) edge
  refine ⟨G.r,α,ρ,m,M,L,G.A s.covered,G.X s.covered,G.rad,G.inner,hα,hρ,hm,hM,hL,?_⟩
  intro y
  obtain ⟨endpt,lip,bounds,blowup,minimum⟩ := all y
  exact ⟨endpt,lip,bounds,blowup,fun t ht =>
    ⟨(minimum t ht).1,rfl,(minimum t ht).2⟩⟩

variable [FiniteDimensional ℝ E]

theorem smooth (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol)
    (orig : WeakPerturbation N per center radius J) (hK : 0 < K) :
    ContDiff ℝ 10 (T s.covered) ∧ ContDiff ℝ 10 (chart s.covered).center ∧
      ContDiff ℝ 10 (chart s.covered).location := by
  have tests := spacing_test s.matchData hτ hT s.narrow s.positive orig
    (s.geometry hτ hT tight) hK s.jbound
  have clock (i) := (clock_smooth s.matchData i).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  exact tests.regular s.covered clock (N := 10) s.jbound s.pbound
    (s.matchData.position hτ hT s.narrow)

theorem formation (sys : Symmetric A D B Ω)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol)
    (orig : WeakPerturbation N per center radius J) (hK : 0 < K)
    (hn : 1 ≤ ν) (speed : SpeedBound (problem A D Ω 0) B b.K ν)
    {L : ℝ} (bound : ∀ y, |T s.covered y - Plane.T w x₀| + |(chart s.covered).center y| +
      |(chart s.covered).location y - (x₀+Plane.T w x₀*w x₀)| ≤ L*size N center radius J) :
    Formation A D Ω f w x₀ ℓ J b.K ν L (size N center radius J) (chart s.covered) := by
  have sol := glued_solution s.matchData s.positive s.fields s.covered
  have first := flat_minimum s.matchData s.positive hτ hT s.narrow tight s.small s.covered
  have life := sol.lifespan sys b.compact b.inside (s.matchData.periodic_field s.covered)
    (chart s.covered) first
  obtain ⟨embed,all,fib⟩ := (chart s.covered).full_cusp_atlas
  refine ⟨s.matchData.label,s.matchData.ref,sol,⟨_,first,life⟩,s.smooth hτ hT tight orig hK,
    fun l => ⟨s.matchData.periodic_center s.covered l,s.matchData.periodic_location s.covered l⟩,
    bound,embed,all,fib,s.tube hτ hT tight,?_⟩
  exact incoming_boundary (Q := problem A D Ω (field s.covered))
    sys b.compact b.inside hn speed sol.classical (fun _ _ => rfl)
    sol.topPeriod sol.fieldPeriod sol.positive s.fields.nonneg s.shallow
    (Assembly.slope s.covered s.fields) (chart s.covered)

end Foliation
end
end Cusp.FullClock

#print axioms Cusp.FullClock.Foliation.formation
