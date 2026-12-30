import MHDFourCusp.TiltedMovingSoftPlan

/-!
# An integrated layer with all flux and low derivative costs discharged
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open MaterialShrink (energyUnits normalUnits smooth_on_slice energyUnits_lower normalUnits_upper)
open PressureEnergy (Space)
open MeasureTheory
open TerminalTrace (through)

variable {p : LayerPlan} {k : Cut} {b : Box} {μ : ℝ → ℝ} {ε : ℝ}

theorem WeightedCell.min (h : WeightedCell p k b μ ε) (s : ℝ) (hs : s ∈ Icc b.start b.stop)
    (z : Cell b) : k.q.J (k.F (event s z)) ∈ Icc (μ s) 1 := by
  obtain ⟨_,_,m⟩ := h.material
  have row := m.regular s hs z z.property
  simp only [event_none] at row
  exact ⟨row.min,row.spacing⟩

theorem WeightedCell.point (h : WeightedCell p k b μ ε) :
    b.On (k.AtPoint ε p.M p.L) := by
  obtain ⟨_,_,m⟩ := h.material
  exact fun s hs z hz => (m.core s hs z hz).point

theorem WeightedCell.bound (h : WeightedCell p k b μ ε) (he : ε ∈ Ioo (0:ℝ) 1)
    (s) (hs : s ∈ Icc b.start b.stop) : μ s ≤ p.cap*ε^50 :=
  (Closing.fall h.clock hs).trans (h.cap.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.1.le he.2.le (by decide)) p.hcap))

theorem LayerPlan.layer (p : LayerPlan) {n : ℕ} {E : ℝ} (hn : 23 ≤ n)
    (hN : n+1 ≤ p.N) (hE : 0 ≤ E) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {k : Cut} {b : Box} {μ : ℝ → ℝ},
      WeightedCell p k b μ ε → AtLevel p k b μ ε (n+1) E →
      k.lowerEnergy b n (lowerScale p.N n (μ b.start) μ) b.stop ≤ p.entry+1 := by
  let B := p.w.cutDerivativeCost p.P p.H
  let K := Real.sqrt (p.L^2*p.M)
  have hn' : 0 < n := by omega
  have hu : 1 ≤ p.w.low := (le_add_of_nonneg_left p.hlow).trans p.enough
  obtain ⟨F,hF,bulk⟩ := lower_point_family hn' hN p.w p.M p.L p.P p.c p.A B K
    (p.w.metricDerivativeCost p.H) p.cap p.ν₀ p.t p.Ξ p.X hu p.hcap p.region p.pressure
    p.test p.time p.normal p.side p.compact p.coefficients p.payment
  have win := low_from_next p.a p.d E p.cap p.κ p.width p.area p.low
    p.hcap p.hκ p.hwidth p.harea p.hlow
  have step := lower_step (M := p.M) (A := p.A) (P := p.P) (B := B) (H := p.face)
    hn' hN p.hκ p.hcap hF hE p.hvar
  filter_upwards [step,win,Ioo_mem_nhdsGT zero_lt_one] with ε pay low he
  intro k b μ h prev
  have point := h.point
  have start := h.clock.pos _ (left_mem_Icc.mpr b.time)
  have init := (h.regular.lower_entry (N := p.N) (hN.trans_eq h.order.symm)
    start (point b.start (left_mem_Icc.mpr b.time))).trans h.energy
  obtain ⟨D,R,m⟩ := h.material
  obtain ⟨ψ,hψ,h₀,hb,hg⟩ := h.tilt
  have small := low (by omega : 5 ≤ n) hN h.size h.clock h.cap h.initial h.near h.min prev
  refine (pay h.order h.regular h.clock h.cap h.weight h.variation h.collar m.core prev ?_).trans
    (add_le_add init le_rfl)
  intro s hs z hz v hv
  have ht := Ico_subset_Icc_self hs
  have reg := m.regular s ht z hz
  have core := m.core s ht z hz
  simp only [event_none] at reg core
  have cap := (h.bound he s ht).trans (show p.cap*ε^50 ≤ 2*p.cap*ε^50 from by
    have := p.hcap
    nlinarith only [mul_nonneg p.hcap (pow_nonneg he.1.le 50)])
  refine bulk ψ hψ h₀ hb k (event s z) (μ s) (μ b.start) ε R _ _ v h.order h.time
    hg h.height (h.parent s ht z hz) (h.lapse s ht z hz) cap (Closing.fall h.clock ht)
    h.clock.initial hv core (m.background s ht z hz) reg (m.germs s ht z hz) ?_
  exact fun β hβ hl => (small s ht ⟨z,hz⟩ β hβ hl).trans p.enough

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.WeightedCell.min
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.WeightedCell.point
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.LayerPlan.layer
