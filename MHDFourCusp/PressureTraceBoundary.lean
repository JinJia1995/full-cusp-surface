import MHDFourCusp.PressureTraceCubic
import MHDFourCusp.PressureResidueFullFace
import MHDFourCusp.Contact

/-!
# The physical limiting point in the greatest development

Different regular prefixes may be realized in different developments
of the given data. Greatestness puts them in a single solution. The
derivative comparison uses equality in a neighborhood on the regular
side. We make no assumption about the endpoint being on a boundary.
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
open Hierarchy (translate translate_eq in_cell)
open PressureEnergy (line vec)
variable {x : Cell b} {f g v : Cell b → Q} {X : Cell b → ℝ} {K W : Set Q}
variable {d e g₃ : Cell b → Q} {κ j : ℝ}
open Cusp.FullBoundary (Problem Development Greatest)
open PressureRows (db)
variable {P : Problem 2 State} {D₀ : Development P}

def point (b : Box) (X : Cell b → ℝ) (x : Cell b) :=
  event b.stop x + (X x - PressureRows.label (event b.stop x)) • db

def ray (q : Chart) (x : Cell b) (t : ℝ) := q.graph (event t x)

def Realized (P : Problem 2 State) (b : Box) (q : Chart) :=
  0 < b.start ∧ ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, ∃ d : Development P,
    ray q x t ∈ d.dom ∧ q.u =ᶠ[𝓝 (ray q x t)] d.sol

theorem time_shift (t l : ℝ) (z : Space) :
    Cartesian.time 2 (event t z + l • db) = t := by
  simp [event,PressureEnergy.vec,db,Divergence.dx]
  rfl

theorem Spatial.limit (h : Spatial b q X d e g₃) (x : Cell b) :
    Tendsto (ray q x) (𝓝[<] b.stop) (𝓝 (point b X x)) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[<] b.stop) (𝓝 b.stop) := nhdsWithin_le_nhds
  have ha : Tendsto (fun t => event t x) (𝓝[<] b.stop) (𝓝 (event b.stop x)) :=
    (ht.smul tendsto_const_nhds).add tendsto_const_nhds
  exact ha.add (((h.position.tendsto_at x).sub
    (PressureRows.label.continuous.continuousAt.tendsto.comp ha)).smul tendsto_const_nhds)

theorem Realized.inside (p : Realized P b q) (hd : Greatest D₀) (ht : t ∈ Ico b.start b.stop)
    (x : Cell b) : ray q x t ∈ D₀.dom ∧ q.u =ᶠ[𝓝 (ray q x t)] D₀.sol := by
  obtain ⟨d',hi,hg⟩ := p.2 t ht x
  have hpos : 0 < Cartesian.time 2 (ray q x t) := by
    rw [ray,PressureRows.Chart.graph,time_shift]
    exact p.1.trans_le ht.1
  refine ⟨(hd d').1 hi,hg.trans ?_⟩
  filter_upwards [d'.nhds_of_pos hi hpos] with y hy
  exact ((hd d').2 hy).symm

theorem Realized.frontier (p : Realized P b q) (hd : Greatest D₀)
    (w : Until b q c Y) (h : Spatial b q X d e g₃)
    (r₀ : Sobolev.Residue q x b.stop (f x) (v x)) :
    point b X x ∈ frontier D₀.dom ∧ point b X x ∉ D₀.dom := by
  have ht : 0 < Cartesian.time 2 (point b X x) := by
    rw [point,time_shift]
    exact p.1.trans w.before
  have cl := mem_closure_of_tendsto (h.limit x)
    (eventually_of_mem (Ico_mem_nhdsLT w.before) (fun _ hs => (p.inside hd hs x).1))
  have hn : point b X x ∉ D₀.dom := by
    apply FullBoundary.blowup_excludes D₀ ht (h.limit x)
    apply r₀.diverges.congr'
    filter_upwards [Ico_mem_nhdsLT w.before] with t h'
    have he := (p.inside hd h' x).2.fderiv_eq (𝕜 := ℝ)
    change ‖fderiv ℝ q.u (ray q x t) db‖ = ‖fderiv ℝ D₀.sol (ray q x t) db‖
    rw [he]
  exact ⟨⟨cl,fun hi => hn (interior_subset hi)⟩,hn⟩

end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
