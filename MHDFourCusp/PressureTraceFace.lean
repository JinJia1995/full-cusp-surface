import MHDFourCusp.PressureTracePrefix
import MHDFourCusp.PressureResidue

/-!
# The spacings at the last face

The label set is the whole closed cell, with both transverse periods.
There is no uniqueness hypothesis on the spatial minimizers.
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

def zeros (f : Cell b → Q) : Set (Cell b) := {x | (f x).2.1.1 = 0}

def NoGap (b : Box) (q : Chart) :=
  ¬ ∃ j : ℝ, 0 < j ∧ ∀ s ∈ Ico b.start b.stop, j ≤ μ b q s

structure Face (b : Box) (q : Chart) (c Y : ℝ) (f v : Cell b → Q) : Prop where
  cont : Continuous f
  contTime : Continuous v
  limit : TendstoUniformly (values b q []) f (𝓝[<] b.stop)
  time : TendstoUniformly (values b q [none]) v (𝓝[<] b.stop)
  rate : ∀ x, c ≤ -(v x).2.1.1 ∧ -(v x).2.1.1 ≤ (1+1/20)*c
  nonneg : ∀ x, 0 ≤ (f x).2.1.1
  strip : ∀ s ∈ Ico b.start b.stop, ∀ x,
    (f x).2.1.1 + c * (b.stop-s) ≤ level b q s x ∧
    level b q s x ≤ (f x).2.1.1 + ((1+1/20)*c) * (b.stop-s)
  error : ∀ s ∈ Ico b.start b.stop, ∀ x,
    ‖v x - values b q [none] s x‖ ≤ radius c Y (b.stop-s)

namespace Until
variable (w : Until b q c Y)
include w

theorem speed (ht : t ∈ Ico b.start b.stop) (x : Cell b) :
    c ≤ -(values b q [none] t x).2.1.1 ∧ -(values b q [none] t x).2.1.1 ≤ (1+1/20)*c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := w.pieces t ht
  have hb : t ∈ Icc (through b t ht.1).start (through b t ht.1).stop := right_mem_Icc.mpr ht.1
  let π : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have he : (values b q [none] t x).2.1.1 = Top.dJ q (event t x) .t := by
    rw [Top.dJ,PressureEnergy.partial_eq ((w.smooth ht x).valid.J_D 0).diff]
    exact (jet_linear (w.smooth ht x).packed π [none]).symm
  rw [he]
  exact ⟨h.falls t hb x x.property,h.narrow t hb x x.property⟩

theorem face : ∃ f v, Face b q c Y f v := by
  obtain ⟨f,hf,hf',_⟩ := w.trace (β := []) (by decide)
  obtain ⟨v,hv,hv',herr⟩ := w.trace (β := [none]) (by decide)
  obtain ⟨G,_,hg,hp,hb⟩ := w.spacing.limit
  have eq (x : Cell b) : (f x).2.1.1 = G x :=
    tendsto_nhds_unique (hf'.tendsto_at x).snd_nhds.fst_nhds.fst_nhds (hg.tendsto_at x)
  refine ⟨f,v,hf,hv,hf',hv',?_,fun x => (eq x).symm ▸ hp x,?_,herr⟩
  · intro x
    have ht := (hv'.tendsto_at x).snd_nhds.fst_nhds.fst_nhds.neg
    exact isClosed_Icc.mem_of_tendsto ht
      (eventually_of_mem (Ico_mem_nhdsLT w.before) (fun _ hs => w.speed hs x))
  · intro s hs x
    rw [eq x]
    exact hb s hs x

end Until
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
