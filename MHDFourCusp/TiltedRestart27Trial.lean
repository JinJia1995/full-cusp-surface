import MHDFourCusp.TiltedJointPhysicalCubic
import MHDFourCusp.TiltedJointDomain
import MHDFourCusp.TiltedChartTrial

/-!
# Open trials on the original maximal pressure history

The packed integral is used at its actual uniform bound. The restart
field is discharged by the same atlas advance used for the terminal
argument. No implication from vanishing terminal spacing is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 9500
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Axis Chart Eigen db dy HasD)
open PressureEnergy (Box event)
open Divergence (dt)
open Recovery.Product (pulledPositionJet)
open MHDFourCusp.Terminal (lower lower_pos)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted
  (Lapse atlas position Represents sectionPoint sectionPoint_eq)
open scoped ContDiff

/-- The normal width in the budget is the real width factor. In
particular its two pressure walls do not enlarge the integration box. -/
def Fiber.entranceBudget (i : Family) (d Δ E B₀ J₀ : ℝ)
    (hΔ : 0 < Δ) (hB : 0 ≤ B₀) : Fiber.Budget where
  A := CartesianEnergy.bottom d
  C := CartesianEnergy.top d
  E := E
  Δ := Δ
  area := (2*Real.pi)^2
  B₀ := B₀
  J₀ := J₀
  d := lower i
  hΔ := hΔ
  ha := by positivity
  hB := hB
  hd := lower_pos i

namespace Cut

/-- All the entries of the trial are for the very same chart and the
same maximal development. Only the old prefix is used for the integral.
The two time intervals involved in a restart use this same physical
clock, including at the old seam. -/
theorem CanonicalLast.trial {P : Problem 2 State} {u : Development P} {q : Chart}
    {φ : Point → ℝ} {k : Cut} {B : Box} {i : Family} {e : Eigen} {K W : Set Q}
    {ε d Δ c K₀ R A T B₀ J₀ E : ℝ} {S : Set ℝ} {hw : 0 < Δ*ε^2} {hT : 0 < T}
    {sub : Icc (entryBox hw hT.le).lo (entryBox hw hT.le).hi ⊆ Icc B.lo B.hi}
    {hg : Lapse B k.g}
    (h : k.CanonicalLast (entryBox hw hT.le) i ε T B₀ K)
    (hΔ : 0 < Δ) (hB : 0 ≤ B₀) (order : 16 ≤ k.N) (width : Δ*ε^2 ≤ d)
    (reg : NormalRows.Region (symbols e) K W) (heq : k.q.e = e.scaled ε)
    (hq : k.q = position q φ) (ht : k.t = Cartesian.time 2) (ho : k.d₀ = B.start • dt)
    (ht₀ : 0 < B.start) (ready : ReadyFace i B k.q d ε K₀)
    (tr : PressureTrace i B k.q ε R A)
    (curve : ∀ z ∈ Icc B.lo B.hi, ε^5 < Hierarchy.curvature k.q (event B.start z))
    (runs : ∀ s ∈ Ico 0 T, (atlas q u.dom u.sol c sub hg).Runs φ s)
    (upper : T ∈ upperBounds S) :
    let b := entryBox hw hT.le
    cutMinimum b (k.q.J ∘ k.F) 0 ≤ (51/50)*i.k*ε^51 →
    (∀ z : Cell b, k.q.J (k.F (event 0 z)) ≤ 1) →
    (∀ z : Cell b, |(jet [none] (state k.q ∘ k.F) (event 0 z)).2.1.1 + ε*i.k| ≤ J₀*ε^2) →
    (∀ z : Cell b, Metric.closedBall (LowerMatrix.normalized ε (state k.q (event B.start z)))
      (ε^4) ⊆ K) →
    (∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
      ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ B₀) →
    (∀ s ∈ Ico 0 T, PaidSlice b.lo b.hi (Cartesian.spatial 2) Cartesian.e none
      (state k.q ∘ k.F) (pulledPositionJet k.q k.F) k.N ε E s) →
    (T ≤ (51/49)*ε^50 → ∀ j > (0:ℝ), (∀ s ∈ Ico 0 T, j ≤ cutMinimum b (k.q.J ∘ k.F) s) →
      k.RestartMass b ε T → ∃ v ∈ S, T < v) →
    ∀ α : Cell b → ℝ, (∀ y : Cell b, k.g (event 0 y) = α y) →
      ∃ t : Fiber.Trial u q B.start i ε α (Fiber.entranceBudget i d Δ E B₀ J₀ hΔ hB),
        t.q = k.q ∧ t.F = k.F ∧ t.T = T ∧ t.N = k.N ∧ t.S = S := by
  intro b low cap rate balls jets paid restart α clock
  have htime : k.t dt = 1 := by rw [ht]; simp [Cartesian.time,dt,Cartesian.e]
  have hb : k.t db = 0 := by
    rw [ht]
    change Cartesian.time 2 (Cartesian.e (some 0)) = 0
    simp [Cartesian.time,Cartesian.e]
  have hy (j : Axis) : k.t (dy j) = 0 := by
    rw [ht]
    change Cartesian.time 2 (Cartesian.e (some j.succ)) = 0
    simp [Cartesian.time,Cartesian.e]
  have zero : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  obtain ⟨floor,curv⟩ := canonical_entry_curvature hw hT.le width hb hy ho ready tr
    (h.germs 0 zero) curve
  have sectionEq (s : ℝ) (y : Cell b) : k.F (event s y) = sectionPoint B k.g s y := by
    rw [sectionPoint_eq hg,F,ht,ho]
  have side : b.lo 0 < b.hi 0 := by
    change -(Δ*ε^2) < Δ*ε^2
    linarith only [hw]
  refine ⟨{
    q := k.q
    F := k.F
    T := T
    pos := hT
    row := by rw [hq]; rfl
    initial := ?_
    clock := ?_
    positive := ?_
    N := k.N
    order := order
    sub := CartesianEnergy.cells width
    sides := Fin.cases side b.period
    left := le_rfl
    right := le_rfl
    area := ?_
    e := e
    K := K
    W := W
    reg := reg
    scaled := heq
    lapse := k.g
    cont := hg.cont
    data := ?_
    low := low
    cap := cap
    rate := rate
    floor := floor
    curve := curv
    balls := ?_
    jets := jets
    paid := ?_
    S := S
    upper := upper
    restart := ?_ },rfl,rfl,rfl,rfl,rfl⟩
  · intro y
    have he : φ (sectionPoint B k.g 0 y) = q.Φ (event B.start y) := (runs 0 zero).initial y
    rw [sectionPoint,zero_mul,add_zero] at he
    rw [hq]
    exact he
  · intro s y
    change k.F (event s y) = event (B.start+s*α y) y
    rw [sectionEq,sectionPoint,clock]
  · intro y
    rw [← clock]
    exact add_pos ht₀ (mul_pos hT (hg.size y (sub y.property)).1)
  · change (2*Real.pi)^2 ≤ (2*Real.pi-0)*(2*Real.pi-0)
    rw [sub_zero,sq]
  · intro s hs y x
    have a : k.Germs x := h.germs s hs y
    have hd := a.lapse.differentiableAt (by simp)
    have rep : Represents u.dom u.sol k.q c (k.F x) := by
      change Represents u.dom u.sol k.q c (k.F (event s y))
      rw [hq,sectionEq]
      exact (runs s hs).valid s (right_mem_Icc.mpr hs.1) y
    refine ⟨a.smooth,?_,?_,h.near s hs y,rep.inside,rep.field⟩
    · simpa only [F,affineClock,add_zero] using
        (PressureRows.clockChange_time k.t dt k.g x hd htime a.time.self_of_nhds).add
          (HasD.const x dt k.d₀)
    · simpa only [F,affineClock,a.normal.self_of_nhds,mul_zero,zero_smul,add_zero] using
        (PressureRows.clockChange_side k.t dt k.g x db hd hb).add (HasD.const x db k.d₀)
  · intro y
    change Metric.closedBall (LowerMatrix.normalized ε (state k.q (k.F (event 0 y)))) (ε^4) ⊆ K
    rw [canonical_entry_point hb hy ho]
    exact balls y
  · intro f L V t ht _ _ _ s hs
    exact paid s ⟨hs.1,hs.2.trans_lt ht.2⟩
  · intro f L short j hj bound slices
    exact restart short j hj bound ⟨E,slices⟩

end Cut
end MHDFourCusp.MHD.PressureWord.Top.Joint
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.CanonicalLast.trial
