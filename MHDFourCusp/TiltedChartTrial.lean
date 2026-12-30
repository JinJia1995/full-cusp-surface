import MHDFourCusp.TiltedChartSheet

/-!
# Sheets from estimates on open pressure histories

The budget is fixed before the amplitude, the development, the cell and
the clock. A trial contains no terminal trace or contact label. The paid
slice estimate is tested only on prefixes satisfying the improving clock,
and the restart test is used only in the presence of a positive floor.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart Eigen HasD db)
open Divergence (dt)
open MaterialShrink (normalUnits)
open scoped ContDiff

/-- Constants common to the trial histories at all sufficiently small amplitudes. -/
structure Budget where
  A : Strip.Point 2
  C : Strip.Point 2
  E : ℝ
  Δ : ℝ
  area : ℝ
  B₀ : ℝ
  J₀ : ℝ
  d : ℝ
  hΔ : 0 < Δ
  ha : 0 < area
  hB : 0 ≤ B₀
  hd : 0 < d

variable {P : Problem 2 State} {a b : Strip.Point 2}

/-- The physical clock map is prescribed on label rays. Only its time
coordinate, not the pressure graph or the field, is tested at the top. -/
structure Trial (u : Development P) (q₀ : Chart) (t₀ : ℝ) (i : Family) (ε : ℝ)
    (g : Icc a b → ℝ) (w : Budget) where
  q : Chart
  F : Point → Point
  T : ℝ
  pos : 0 < T
  row : q.e = q₀.e
  initial : ∀ y : Icc a b, q.Φ (atLabel t₀ y) = q₀.Φ (atLabel t₀ y)
  clock : ∀ s, ∀ y : Icc a b, F (atLabel s y) = atLabel (t₀+s*g y) y
  positive : ∀ y : Icc a b, 0 < t₀ + T*g y
  N : ℕ
  order : 16 ≤ N
  sub : Icc a b ⊆ Icc w.A w.C
  sides : ∀ j, a j < b j
  left : a 0 ≤ -(w.Δ*ε^2)
  right : w.Δ*ε^2 ≤ b 0
  area : w.area ≤ (b 1-a 1)*(b 2-a 2)
  e : Eigen
  K : Set Q
  W : Set Q
  reg : NormalRows.Region (symbols e) K W
  scaled : q.e = e.scaled ε
  lapse : Point → ℝ
  cont : Continuous lapse
  data : ∀ s ∈ Ico 0 T, ∀ y : Icc a b, let x := atLabel s y
    Smooth q (F x) ∧ HasD x dt F (lapse x • dt) ∧ HasD x db F db ∧
    (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (state q ∘ F) z) ∧ q.graph (F x) ∈ u.dom ∧
    q.u =ᶠ[𝓝 (q.graph (F x))] u.sol
  low : packedMin a b (Cartesian.spatial 2) Cartesian.e none (state q ∘ F) 0 ≤ (51/50)*i.k*ε^51
  cap : ∀ y : Icc a b, q.J (F (atLabel 0 y)) ≤ 1
  rate : ∀ y : Icc a b, |(jet [none] (state q ∘ F) (atLabel 0 y)).2.1.1 + ε*i.k| ≤ w.J₀*ε^2
  floor : ∀ y : Icc a b, w.d*(y.val 0)^2 ≤ q.J (F (atLabel 0 y))
  curve : ∀ y : Icc a b, ε^5 < jet [some 0,some 0] (q.J ∘ F) (atLabel 0 y)
  balls : ∀ y : Icc a b, Metric.closedBall (normalUnits ε (state q (F (atLabel 0 y)))) (ε^4) ⊆ K
  jets : ∀ y : Icc a b, ∀ β : Word, β.length ≤ 13 →
    ‖jet β (normalUnits ε ∘ (state q ∘ F)) (atLabel 0 y)‖ ≤ w.B₀
  paid : let f := state q ∘ F
    let L := Cartesian.spatial 2
    let V := spacingJet a b L Cartesian.e none f [none]
    ∀ t ∈ Ico 0 T, Time.Clock (packedMin a b L Cartesian.e none f) 0 t (clockFactor i*ε) →
      (∀ s ∈ Icc 0 t, ∀ y : Icc a b, q.J (F (atLabel s y)) ≤ 1) →
      (∀ s ∈ Icc 0 t, ∀ y, |V s y - V 0 y| ≤ 2*ε^5) →
      ∀ s ∈ Icc 0 t, PaidSlice a b L Cartesian.e none f (fun β => jet β (q.Φ ∘ F)) N ε w.E s
  S : Set ℝ
  upper : T ∈ upperBounds S
  restart : let f := state q ∘ F
    let L := Cartesian.spatial 2
    T ≤ (51/49)*ε^50 → ∀ j > (0:ℝ),
      (∀ s ∈ Ico 0 T, j ≤ packedMin a b L Cartesian.e none f s) →
      (∀ s ∈ Ico 0 T, PaidSlice a b L Cartesian.e none f (fun β => jet β (q.Φ ∘ F)) N ε w.E s) →
      ∃ t ∈ S, T < t

/-- The smallness threshold depends only on the budget and the family.
In particular it works simultaneously for every trial in a ball of slopes. -/
theorem Budget.sheets (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
      ∃ h : Sheet u q₀ t₀ i ε g, h.T = d.T ∧ h.q = d.q ∧ h.F = d.F ∧ h.B = w.B₀+1 := by
  filter_upwards [terminal_of_paid w.A w.C w.E w.Δ w.area w.B₀ w.J₀ w.d
    w.hΔ w.ha w.hB w.hd i] with ε terminal
  intro P u q₀ t₀ a b g d
  have path (y : Icc a b) : Continuous (fun s => d.F (atLabel s y)) := by
    simp only [d.clock]
    have ht : Continuous (fun s : ℝ => t₀+s*g y) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (ht.smul (continuous_const (y := dt))).add continuous_const
  have stamp (y : Icc a b) : 0 < Cartesian.time 2 (d.F (atLabel d.T y)) := by
    rw [d.clock]
    simpa [atLabel,Cartesian.time,dt,Cartesian.e] using d.positive y
  obtain ⟨G,last,dyn⟩ := terminal u d.q d.F d.lapse d.e d.K d.W a b d.N d.T d.S
    d.pos d.order d.sub d.sides d.left d.right d.area d.reg d.scaled d.cont path stamp d.data
    d.low (fun y => ⟨d.cap y,d.rate y⟩) d.floor d.curve d.balls d.jets d.paid d.upper d.restart
  exact ⟨⟨d.q,d.F,d.T,d.pos,_,G,w.B₀+1,d.row,d.initial,d.clock,last,dyn⟩,rfl,rfl,rfl,rfl⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
