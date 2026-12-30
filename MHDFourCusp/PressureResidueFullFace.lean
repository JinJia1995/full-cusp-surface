import MHDFourCusp.PressureResidueFull
import MHDFourCusp.PressureTraceContact

/-!
# The terminal zero set and the Cartesian differential

Every terminal label belongs to exactly one of two cases. At a zero
the differential has the nonzero residue determined by its two traces.
Away from the zero set the entire Cartesian differential has an
unscaled limit. In both cases the graph is sampled from the left.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace.Face
open Cusp Set Filter Topology
open PressureRows (Chart db)
open PressureEnergy (Box event)
open Top (Cell)
open Sobolev (columns graphSpeed longitudinalValue)
open scoped ContDiff

variable {b : Box} {q : Chart} {c Y : ℝ} {f v : Cell b → Q} {K W : Set Q} {x : Cell b}

variable (h : Face b q c Y f v) (w : Until b q c Y)
  (hr : NormalRows.Region (symbols q.e) K W)
  (hk : ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, state q (event t x) ∈ K)
include h w hr hk

theorem trace_regular (x : Cell b) : (symbols q.e).RegularAt (f x) := by
  have hm : f x ∈ K := hr.compact.isClosed.mem_of_tendsto (h.limit.tendsto_at x)
    (eventually_of_mem (Ico_mem_nhdsLT w.before) (fun t ht => hk t ht x))
  exact hr.smooth _ (hr.inside hm)

theorem full_residue (hx : x ∈ zeros f) : Sobolev.FullResidue q x b.stop (f x) (v x) :=
  Sobolev.full_residue w.before (fun _ ht => w.smooth ht x) (h.limit.tendsto_at x)
    (h.time.tendsto_at x) hx (by linarith only [w.spacing.speed,(h.rate x).1])
    (h.trace_regular w hr hk x)

theorem regular_longitudinal (hx : x ∉ zeros f) :
    Tendsto (fun t => fderiv ℝ q.u (q.graph (event t x)) db) (𝓝[<] b.stop)
      (𝓝 (longitudinalValue q (f x))) :=
  Sobolev.regular_longitudinal w.before (fun _ ht => w.smooth ht x) (h.limit.tendsto_at x)
    hx (h.trace_regular w hr hk x).R.continuousAt

theorem regular_matrix (hx : x ∉ zeros f) :
    let p := longitudinalValue q (f x)
    Tendsto (fun t => fderiv ℝ q.u (q.graph (event t x))) (𝓝[<] b.stop)
      (𝓝 (columns ((v x).1 - graphSpeed q (f x) • p) p
        (fun j => (f x).2.2.2 j - (f x).2.1.2 j • p))) :=
  Sobolev.regular_matrix w.before (fun _ ht => w.smooth ht x) (h.limit.tendsto_at x)
    (h.time.tendsto_at x) hx (h.trace_regular w hr hk x)

theorem longitudinal_diverges_iff (x : Cell b) :
    Tendsto (fun t => ‖fderiv ℝ q.u (q.graph (event t x)) db‖) (𝓝[<] b.stop) atTop ↔
      x ∈ zeros f := by
  refine ⟨fun hd => ?_,fun hx => (h.residue w hr hk hx).diverges⟩
  by_contra hx
  exact Sobolev.regular_finite w.before (fun _ ht => w.smooth ht x) (h.limit.tendsto_at x)
    hx (h.trace_regular w hr hk x).R.continuousAt hd

theorem matrix_diverges_iff (x : Cell b) :
    Tendsto (fun t => ‖fderiv ℝ q.u (q.graph (event t x))‖) (𝓝[<] b.stop) atTop ↔
      x ∈ zeros f := by
  refine ⟨fun hd => ?_,fun hx => (h.full_residue w hr hk hx).matrix_diverges⟩
  by_contra hx
  have hn := (h.regular_matrix w hr hk hx).norm
  have hp := hn.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨_,h₁,h₂⟩ := (hp.and (hd.eventually (eventually_ge_atTop _))).exists
  exact (not_lt_of_ge h₂) h₁

theorem contact_iff_divergence :
    NoGap b q ↔ ∃ x : Cell b,
      Tendsto (fun t => ‖fderiv ℝ q.u (q.graph (event t x))‖) (𝓝[<] b.stop) atTop := by
  rw [← h.contact w]
  exact exists_congr fun x => (h.matrix_diverges_iff w hr hk x).symm

end MHDFourCusp.MHD.PressureWord.TerminalTrace.Face
end
