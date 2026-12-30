import MHDFourCusp.GeneralSideEndpoint

/-!
# Continuation of every positive-spacing run from the original energy
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open FullCover (Angles Slope)
open PressureRows (Chart Eigen Axis)
open PressureEnergy (Box event Space)
open Divergence (dt)
open Fiber (uniformClockCost torusProfile torusProfile_smooth entranceClock_smooth entranceClock_zero
  torus_clock_jet_uniform torus_clock_jet_uniform_of_pos)
open General.Entry.Sample (Static FaceJets)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open LowerMatrix (normalized normalized_smooth)
open Cut (canonicalCut entryBox)
open scoped ContDiff

variable {B b : Box} {q f : Chart} {e : Eigen} {K : Set Q}
    {η D r A M H E Y ρ T L V B₀ G L₁ H₁ c Λ ν₀ Δ d : ℝ} {N j : ℕ}
    {cut : ℝ → ℝ} {v : Slope}

open FullBoundary (Development Greatest)
open PressureRows (db dy)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (Lapse atlas position)
open General.Entry.Sample (Site spectralSet ScaleRoom)
open Cut (HighField)
open Fiber (HighPencil Trial fieldBudget)
variable {R ε δ : ℝ} {i : Family} {S : Set State} {g : Cauchy.Datum}
    {u : Development (Cauchy.problem S g)} {c₀ : General.PlaneBounds} {B₁ J₁ : ℝ}
    {s : Site c₀ i B₁ J₁ R} {m : ℕ}
open General (background fields)
open General.Entry.Sample (scaled_twice across_units)
open GraphVector.Centered (Branch Room)
open GraphVector.FixedWall (restart_threshold_at)
variable {β C κ : ℝ}

set_option synthInstance.maxHeartbeats 210000

theorem extend (s : Site c₀ i B₁ J₁ R) (hN : 16 ≤ N) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hY : 0 ≤ Y) (hr : 0 < ρ) (safe : General.Slab.Safe ρ) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
        {B : Box} {q : Chart} {β Δ ε A δ : ℝ} {j : ℕ},
        Greatest u → S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
        Aligned s u B q β δ ε η A D j → Walls u B q β (ρ/2) η Δ C N →
        ∀ w : Run u B q η Δ R N, w.Regular Y → w.Extends := by
  let κ := min (s.r/4) (ρ/2)
  have pos := s.lens.pos
  have hk : 0 < κ := by unfold κ; positivity
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    restart_threshold_at ‖(s.e.scaled s.d).ℓ‖ κ (ρ/2) C 1 Y (D+1)
      (norm_nonneg _) hk (half_pos hr) (min_le_right _ _) hC zero_le_one hY] with η hη patch
  intro S g u B q β Δ ε A δ j hu press sub h walls w reg _ a ha floor mass drift
  let k : Cut := ⟨w.chart,Cartesian.time 2,B.start • dt,w.lapse,0,0,N⟩
  let l := q.Φ (event B.start w.cell.lo)
  let r := q.Φ (event B.start w.cell.hi)
  have width : w.cell.lo 0 < w.cell.hi 0 := by
    change -(Δ*η^2) < Δ*η^2
    linarith only [w.width]
  have lo (j : Fin 2) : B.lo j.succ = 0 := by
    rw [h.front.actual.rate.left,CartesianEnergy.bottom_y]
  have hi (j : Fin 2) : B.hi j.succ = 2*Real.pi := by
    rw [h.front.actual.rate.right,CartesianEnergy.top_y]
  have per : ∀ j : Fin 2, Function.Periodic q.u (B.shift j) := by
    obtain ⟨_,ok,_⟩ := h.front.physical
    exact ok.solution
  have near (t : ℝ) (ht : t ∈ Ico 0 w.T) (z : Cell w.cell) :
      ∀ᶠ x in 𝓝 (event t z), Smooth k.q (k.F x) :=
    (reg t ht).1 t (right_mem_Icc.mpr ht.1) z z.property
  obtain ⟨τ,hτ,progress⟩ :=
    patch (Room.make h.field hr safe press sub) u hu q w.φ k B w.cell w.sub w.slow
      w.c l r (ρ/2) a w.T w.z w.d w.v h.front.positive w.pos w.cap le_rfl ha hN width
      (CartesianEnergy.bottom_y (Δ*η^2)) (CartesianEnergy.top_y (Δ*η^2)) lo hi h.eq per (h.row hη.1)
      (h.branch hη.1 (min_le_left _ _)) rfl rfl rfl rfl w.small w.hv (h.start hη hD)
      w.matched w.runs floor near (w.letter reg (by omega)) mass drift (by
        intro z b hz
        obtain ⟨cost,far⟩ := w.wall_bound h hη z b hz
        exact ⟨cost,walls.disks z z.property far,walls.range z z.property far⟩)
  exact ⟨τ,hτ,eventually_of_mem (Ico_mem_nhdsLT w.pos) progress⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.extend
