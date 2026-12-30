import MHDFourCusp.TiltedChartOverlap
import MHDFourCusp.TiltedChartTerminal
import MHDFourCusp.TiltedChartCover
import MHDFourCusp.TiltedChartTorus

/-!
# Actual pressure charts that touch a prescribed transverse fibre

Every clock starts at the same pressure entrance in the same development.
The only compatibility data are at the entrance. The output records the
physical point, the cubic trace and the rank-one pole with the Cartesian
time difference, not merely an abstract zero of the label spacing.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart db)
open Divergence (dt)
open FullCover (Angles Slope qCos vSin rate)
open History (speed)
open Sobolev (poleMatrix)

variable {P : Problem 2 State} {u : Development P}
  {a b : Strip.Point 2} {q₀ : Chart} {i : Family} {t₀ ε κ μ η hi : ℝ}
  {g g' : Icc a b → ℝ}

/-- Packaging of one result from a half-open physical history. -/
structure Sheet (u : Development P) (q₀ : Chart) (t₀ : ℝ) (i : Family) (ε : ℝ)
    (g : Icc a b → ℝ) where
  q : Chart
  F : Point → Point
  T : ℝ
  pos : 0 < T
  m : ℝ → ℝ
  G : Icc a b → ℝ
  B : ℝ
  row : q.e = q₀.e
  initial : ∀ y : Icc a b, q.Φ (atLabel t₀ y) = q₀.Φ (atLabel t₀ y)
  clock : ∀ s, ∀ y : Icc a b, F (atLabel s y) = atLabel (t₀+s*g y) y
  last : LastSpacing i ε 0 T (fun s (y : Icc a b) => q.J (F (atLabel s y))) m G
  dynamics : Dynamics u q F T G i ε B

def Sheet.history (h : Sheet u q₀ t₀ i ε g) : History (Icc a b) i ε :=
  ⟨h.T,h.pos,_,h.m,h.G,h.last⟩

theorem Sheet.ray (h : Sheet u q₀ t₀ i ε g) (y : Icc a b) :
    ChartRay u h.q t₀ y (g y) h.T := by
  obtain ⟨_,_,_,_,_,d,_,_,_,sm⟩ := h.dynamics
  intro s hs
  obtain ⟨mem,germ,_⟩ := d.inside s hs y
  rw [← h.clock s y]
  exact ⟨sm s hs y,mem,germ⟩

theorem Sheet.agree (h : Sheet u q₀ t₀ i ε g) (k : Sheet u q₀ t₀ i ε g')
    (y : Icc a b) (hg : 0 < g y) (hg' : 0 < g' y) :
    h.history.Agree k.history (g y) (g' y) y := by
  intro s hs t ht eq
  change h.q.J (h.F (atLabel s y)) = k.q.J (k.F (atLabel t y))
  rw [h.clock,k.clock]
  exact chart_overlap_at (by rw [h.row,k.row]) ((h.initial y).trans (k.initial y).symm)
    hg hg' (h.ray y) (k.ray y) ⟨hs.1.le,hs.2⟩ ⟨ht.1.le,ht.2⟩ eq

def offset (y₀ : Angles) (y : Icc a b) : Angles := fun j => y.val j.succ - y₀ j

/-- The point is a representative on the physical transverse torus.
The curve, values, differential and expansion all use the same label. -/
def Impact (u : Development P) (q₀ : Chart) (y₀ : Angles) (τ : ℝ) (x : Point) : Prop :=
  Cartesian.time 2 x = τ ∧ (∀ j : Fin 2, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = x (some j.succ)-y₀ j) ∧
  x ∈ frontier u.dom ∧ x ∉ u.dom ∧
  ∃ (a b : Strip.Point 2) (y : Icc a b) (q : Chart) (F : Point → Point) (T : ℝ)
    (X : Icc a b → ℝ) (Z : Icc a b → Q) (R : Icc a b → State) (A G : Icc a b → ℝ) (v : Q),
    q.e = q₀.e ∧ 0 < T ∧ G y = 0 ∧ x = limitPoint F T X y ∧
    DomainTrace u q F T G X Z R A ∧ CubicAt X (fun z => (Z z).1) R A q₀.e.ℓ y ∧
    R y = q₀.e.vector ((Z y).1,(Z y).2.1.2) ∧
    Tendsto (fun s => (τ - Cartesian.time 2 (physicalRay q F y s)) • jacobian u q F y s)
      (𝓝[<] T) (𝓝 (poleMatrix q (Z y) v)) ∧
    Module.finrank ℝ (LinearMap.range (poleMatrix q (Z y) v).toLinearMap) = 1

private theorem clock_time (s r : ℝ) (z : Strip.Point 2) :
    Cartesian.time 2 (atLabel s z + r • db) = s := by
  simp [atLabel,Cartesian.time,db,Divergence.dx,dt,Cartesian.e]

theorem Sheet.impact (h : Sheet u q₀ t₀ i ε g) {y : Icc a b} {y₀ : Angles}
    (hy : h.G y = 0) (hg : g y = 1)
    (per : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset y₀ y j) :
    ∃ x, Impact u q₀ y₀ (t₀+h.T) x := by
  obtain ⟨X,Z,R,A,v,d,_,diff,_⟩ := h.dynamics
  obtain ⟨cubic,vec,_,_,fr,out⟩ := d.contact y hy
  have stamp (s : ℝ) : Cartesian.time 2 (physicalRay h.q h.F y s) = t₀+s := by
    unfold physicalRay Chart.graph
    rw [h.clock,hg,mul_one,clock_time]
  have pole := (diff.pole y hy)
  refine ⟨limitPoint h.F h.T X y,?_,?_,fr,out,a,b,y,h.q,h.F,h.T,X,Z,R,A,h.G,v y,
    h.row,h.pos,hy,rfl,d,?_,?_,?_,pole.2.2⟩
  · unfold limitPoint
    rw [h.clock,hg,mul_one,clock_time]
  · intro j
    unfold limitPoint
    rw [h.clock]
    simpa [offset,atLabel,dt,db,Divergence.dx,Cartesian.e,Pi.single_apply]
      using per j
  · rwa [← h.row]
  · rwa [← h.row]
  · apply pole.1.congr'
    filter_upwards with s
    rw [stamp,add_sub_add_left_eq_sub]

/-- Reach a prescribed fibre in the original development. The untilted
trace is only tested on a *single* longitudinal section. -/
theorem hit (y₀ : Angles) (he : 0 < ε) (hk : 0 < κ) (hκ : κ ≤ 1/12)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (flat : Sheet u q₀ t₀ i ε (fun _ : Icc a b => 1))
    (H : ∀ p : Slope, ‖p‖ ≤ κ →
      Sheet u q₀ t₀ i ε (fun y : Icc a b => speed κ p (offset y₀ y)))
    (order : flat.T ≤ hi) (narrow : hi < flat.T*(1+κ/20))
    (thin : ∃ x ∈ Icc (a 0) (b 0), ∀ y : Icc a b, y.val 0 = x →
      flat.G y ≤ clockFactor i*ε/2*(hi-flat.T))
    (hμ : 0 < μ) (small : η < μ * (flat.T/2) * κ)
    (test : ∀ p hp, (H p hp).history.WellTest (offset y₀) κ μ η p) :
    ∃ (p : Slope) (hp : ‖p‖ < κ), (∀ r hr, (H r hr).T ≤ (H p hp.le).T) ∧
      (∃ y, (H p hp.le).G y = 0 ∧
        ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset y₀ y j) ∧
      ∃ x, Impact u q₀ y₀ (t₀+(H p hp.le).T) x := by
  classical
  let runs := fun p : Slope => if hp : ‖p‖ ≤ κ then (H p hp).history else flat.history
  have live (p) (hp : ‖p‖ ≤ κ) : runs p = (H p hp).history := dif_pos hp
  obtain ⟨l,hl,thin'⟩ := thin
  have bound (p : Slope) (hp : ‖p‖ ≤ κ) (y : Icc a b) : 0 < speed κ p (offset y₀ y) :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (FullCover.torus_rate hk hκ hp _).1
  obtain ⟨p,hp,y,zero,per,peak⟩ := History.torus_contact
    (flat := flat.history) (H := runs) (phase := offset y₀)
    he hk hκ order narrow (by
      intro z
      obtain ⟨y,hy,rate'⟩ := torus_label lo up hl y₀ z
      exact ⟨y,fun p => (rate' κ p).symm,thin' y hy⟩)
    (by
      intro p hp y
      rw [live p hp]
      exact flat.agree (H p hp) y zero_lt_one (bound p hp y))
    (by
      intro p hp r hr y
      rw [live p hp,live r hr]
      exact (H p hp).agree (H r hr) y (bound p hp y) (bound r hr y))
    hμ small (by intro p hp; rw [live p hp]; exact test p hp)
  rw [live p hp.le] at zero peak
  have one (j) : Real.cos (offset y₀ y j) = 1 := (Real.cos_eq_one_iff _).mpr (per j)
  have sin (j) : Real.sin (offset y₀ y j) = 0 := by
    nlinarith only [Real.sin_sq_add_cos_sq (offset y₀ y j),one j]
  have eq : speed κ p (offset y₀ y) = 1 := by
    simp [speed,rate,qCos,FullCover.dot,one,sin]
  refine ⟨p,hp,?_,⟨y,zero,per⟩,(H p hp.le).impact zero eq per⟩
  intro r hr
  have h := peak r hr
  rw [live r hr] at h
  exact h

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
