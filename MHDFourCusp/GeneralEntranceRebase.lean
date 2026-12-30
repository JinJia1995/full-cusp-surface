import MHDFourCusp.GeneralEntranceMonotone
import MHDFourCusp.GeneralFlowBudget

/-!
# Restoring the actual amplitude and the uniform rate on the same trial
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development Greatest)
open PressureRows (Eigen Chart Axis db dy)
open Divergence (dt)
open MaterialShrink (normalUnits)
open FullCover (Angles Slope)
open PressureEnergy (Box event)
open Recovery.Product (pulledPositionJet)
open History (speed)
open scoped ContDiff
variable {P : Problem 2 State} {u : Development P} {q₀ : Chart} {i : Family}
    {a b : Strip.Point 2} {e : Eigen} {K W : Set Q} {w : Budget}
    {t₀ ε η J₀ T E : ℝ} {g : Icc a b → ℝ}

theorem no_floor {Y : Type} [TopologicalSpace Y] {m : ℝ → ℝ} {G : Y → ℝ}
    {J : ℝ → Y → ℝ} (ht : 0 < T) (last : LastSpacing i η 0 T J m G)
    {j : ℝ} (hj : 0 < j) (low : ∀ s ∈ Ico 0 T, j ≤ m s) : False := by
  obtain ⟨y,_,contact⟩ := last.contact
  have h : ∀ᶠ s in 𝓝[<] T, j ≤ fastFactor i*η*(T-s) := by
    filter_upwards [Ico_mem_nhdsLT ht] with s hs
    exact (low s hs).trans ((contact s hs).2.1.trans (contact s hs).2.2)
  have g : j ≤ fastFactor i*η*(T-T) :=
    ge_of_tendsto ((show ContinuousAt (fun s => fastFactor i*η*(T-s)) T by
      fun_prop).tendsto.mono_left nhdsWithin_le_nhds) h
  exact (not_le.mpr hj) (by simpa using g)

theorem Trial.restore (d : Trial u q₀ t₀ i η g w)
    (he : 0 < ε) (h : ε ≤ η)
    (reg : NormalRows.Region (symbols e) K W) (row : d.q.e = e.scaled ε)
    (low : packedMin a b (Cartesian.spatial 2) Cartesian.e none (state d.q ∘ d.F) 0 ≤
      (51/50)*i.k*ε^51)
    (rate : ∀ y : Icc a b,
      |(jet [none] (state d.q ∘ d.F) (atLabel 0 y)).2.1.1 + ε*i.k| ≤ J₀*ε^2)
    (balls : ∀ y : Icc a b,
      Metric.closedBall (normalUnits ε (state d.q (d.F (atLabel 0 y)))) (ε^4) ⊆ K)
    (jets : ∀ y : Icc a b, ∀ β : Word, β.length ≤ 13 →
      ‖jet β (normalUnits ε ∘ (state d.q ∘ d.F)) (atLabel 0 y)‖ ≤ w.B₀)
    (paid : ∀ s ∈ Ico 0 d.T, PaidSlice a b (Cartesian.spatial 2) Cartesian.e none
      (state d.q ∘ d.F) (pulledPositionJet d.q d.F) d.N ε w.E s)
    {G : Icc a b → ℝ} (last : LastSpacing i η 0 d.T
      (fun s (y : Icc a b) => d.q.J (d.F (atLabel s y)))
      (packedMin a b (Cartesian.spatial 2) Cartesian.e none (state d.q ∘ d.F)) G) :
    ∃ t : Trial u q₀ t₀ i ε g {w with J₀ := J₀},
      t.q = d.q ∧ t.F = d.F ∧ t.T = d.T ∧ t.N = d.N ∧ t.S = d.S := by
  have wd : w.Δ*ε^2 ≤ w.Δ*η^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ he.le h 2) w.hΔ.le
  refine ⟨⟨d.q,d.F,d.T,d.pos,d.row,d.initial,d.clock,d.positive,d.N,d.order,d.sub,d.sides,
    d.left.trans (neg_le_neg wd),wd.trans d.right,d.area,e,K,W,reg,row,d.lapse,d.cont,d.data,
    low,d.cap,rate,d.floor,fun y => (pow_le_pow_left₀ he.le h 5).trans_lt (d.curve y),
    balls,jets,?_,d.S,d.upper,?_⟩,rfl,rfl,rfl,rfl,rfl⟩
  · intro _ _ _ t ht _ _ _ s hs
    exact paid s ⟨hs.1,hs.2.trans_lt ht.2⟩
  · intro _ _ _ j hj floor _
    exact (no_floor d.pos last hj floor).elim

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.no_floor
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Trial.restore
