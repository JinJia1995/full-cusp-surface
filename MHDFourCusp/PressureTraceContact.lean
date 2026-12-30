import MHDFourCusp.PressureTraceFace

/-!
# Terminal labels and linear compression

At a terminal zero we compare the earlier minimum with the spacing
on that fixed label. All such labels obey the same estimate. A lower
bound on the terminal spacing is equivalent to a uniform positive gap.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open Top (Tube Cell level μ)
open Hierarchy (direct)
open Sobolev (Embeds path factor)
open scoped ContDiff

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State}
  {r R D c s t A M C L Y : ℝ} {N : ℕ} {β : Word} {z : Space}
variable {f v : Cell b → Q} {K W : Set Q}
namespace Face
variable (h : Face b q c Y f v)
include h

theorem compact : IsCompact (zeros f) :=
  (isClosed_eq h.cont.snd.fst.fst continuous_const).isCompact

theorem contact (w : Until b q c Y) : (zeros f).Nonempty ↔ NoGap b q := by
  constructor
  · rintro ⟨x,hx⟩ ⟨j,hj,hl⟩
    have hh : j ≤ (f x).2.1.1 := by
      refine ge_of_tendsto (h.limit.tendsto_at x).snd_nhds.fst_nhds.fst_nhds ?_
      filter_upwards [Ico_mem_nhdsLT w.before] with t ht
      exact (hl t ht).trans ((w.spacing.minimum t ht).2 ⟨x,rfl⟩)
    exact (not_le.mpr hj) (hh.trans_eq hx)
  · intro ng
    letI : Nonempty (Cell b) := ⟨⟨b.lo,left_mem_Icc.mpr b.sides⟩⟩
    obtain ⟨_,_,hg,_,x,hx,_⟩ := w.spacing.contact ng
    exact ⟨x,(tendsto_nhds_unique
      (h.limit.tendsto_at x).snd_nhds.fst_nhds.fst_nhds (hg.tendsto_at x)).trans hx⟩

theorem cone (w : Until b q c Y) {x : Cell b} (hx : x ∈ zeros f)
    (ht : t ∈ Ico b.start b.stop) :
    c * (b.stop-t) ≤ μ b q t ∧ μ b q t ≤ level b q t x ∧
    level b q t x ≤ ((1+1/20)*c) * (b.stop-t) := by
  obtain ⟨z,hz⟩ := (w.spacing.minimum t ht).1
  have hu := (h.strip t ht x).2
  change (f x).2.1.1 = 0 at hx
  rw [hx,zero_add] at hu
  exact ⟨(le_add_of_nonneg_left (h.nonneg z)).trans
    ((h.strip t ht z).1.trans_eq hz),(w.spacing.minimum t ht).2 ⟨x,rfl⟩,hu⟩

theorem lifespan (w : Until b q c Y) (ng : NoGap b q) :
    μ b q b.start / ((1+1/20)*c) ≤ b.stop - b.start ∧
    b.stop - b.start ≤ μ b q b.start / c := by
  obtain ⟨x,hx⟩ := (h.contact w).mpr ng
  obtain ⟨hl,hm,hu⟩ := h.cone w hx (t := b.start) ⟨le_rfl,w.before⟩
  have hp := w.spacing.speed
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hm.trans hu),
    (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact hl)⟩

theorem residue (w : Until b q c Y) (hr : NormalRows.Region (symbols q.e) K W)
    (hk : ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, state q (event t x) ∈ K)
    {x : Cell b} (hx : x ∈ zeros f) : Sobolev.Residue q x b.stop (f x) (v x) :=
  Sobolev.residue_on_range hr w.before (fun _ ht => w.smooth ht x) (fun t ht => hk t ht x)
    (h.limit.tendsto_at x) (h.time.tendsto_at x) hx
    (by linarith only [w.spacing.speed,(h.rate x).1])

end Face
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
