import MHDFourCusp.PressureTraceClock
import TraceLimit

/-!
# A pressure cell with a possibly singular last face

Each prefix can use its own energy multiplier and order. The chart
and the rate must be common. Only the bound for the low derivative
cost has to be independent of the right endpoint.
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

def through (b : Box) (t : ℝ) (h : b.start ≤ t) : Box :=
  { b with stop := t, time := h }

def Controlled (b : Box) (q : Chart) (c Y : ℝ) :=
  ∃ (cut : ℝ → ℝ) (u : State) (r R D A M C : ℝ) (N : ℕ),
    Tube b q cut u r R D c ∧ 16 ≤ N ∧ Embeds b C ∧ 0 ≤ C ∧
    (∀ y ∈ Icc b.start b.stop, Sobolev.Collar b q N A y) ∧
    (∀ y ∈ Icc b.start b.stop, direct b q N y ≤ M) ∧ factor b C A M ≤ Y

structure Until (b : Box) (q : Chart) (c Y : ℝ) : Prop where
  before : b.start < b.stop
  pieces : ∀ t, ∀ ht : t ∈ Ico b.start b.stop, Controlled (through b t ht.1) q c Y

def values (b : Box) (q : Chart) (β : Word) (t : ℝ) (x : Cell b) :=
  path q β x t

namespace Until
variable (w : Until b q c Y)
include w

theorem smooth (ht : t ∈ Ico b.start b.stop) (x : Cell b) : Smooth q (event t x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := w.pieces t ht
  exact h.smooth t (right_mem_Icc.mpr ht.1) _ x.property

theorem spacing : StripNorm.SpacingPath (level b q) (μ b q) b.start b.stop c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := w.pieces b.start ⟨le_rfl,w.before⟩
  refine ⟨w.before,h.rate,?_,fun _ ht x => (w.smooth ht x).valid.positive,?_,?_⟩
  · intro v hv
    exact continuous_iff_continuousAt.mpr fun z =>
      (show ContinuousAt q.J (event v z) from (w.smooth hv z).frame.J.continuousAt).comp
        (f := fun z : Cell b => event v z)
        (Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)).continuousAt
  · intro v hv
    obtain ⟨_,_,_,_,_,_,_,_,_,k,_⟩ := w.pieces v hv
    exact k.toStrip.minimum (t := v) (right_mem_Icc.mpr hv.1)
  · intro v hv ℓ hℓ x
    obtain ⟨_,_,_,_,_,_,_,_,_,k,_⟩ := w.pieces v hv
    exact squeeze k (t := v) (right_mem_Icc.mpr hv.1) hℓ x

theorem modulus (ht : t ∈ Ico b.start b.stop) (hs : s ∈ Icc b.start t)
    (hb : β.length ≤ 13) (x : Cell b) :
    ‖values b q β t x - values b q β s x‖ ≤ radius c Y (t-s) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,hn,e,hC,hc,hm,hY⟩ := w.pieces t ht
  refine (holder e hC h hn hc hm (t := t) (right_mem_Icc.mpr ht.1) hs hb x.property).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hY zero_le_two) h.rate.le) (Real.sqrt_nonneg _)

theorem trace (hb : β.length ≤ 13) :
    ∃ g : Cell b → Q, Continuous g ∧ TendstoUniformly (values b q β) g (𝓝[<] b.stop) ∧
      ∀ t ∈ Ico b.start b.stop, ∀ x, ‖g x - values b q β t x‖ ≤ radius c Y (b.stop-t) := by
  have hw : Continuous (radius c Y) := by unfold radius; fun_prop
  obtain ⟨g,hg,he⟩ := StripNorm.uniform_trace (F := values b q β) w.before hw
    (by simp [radius]) (fun _ ht _ hs x => w.modulus ht hs hb x)
  refine ⟨g,hg.continuous ?_,hg,he⟩
  filter_upwards [Ico_mem_nhdsLT w.before] with v hv
  exact continuous_iff_continuousAt.mpr fun z =>
    (jet_smooth (w.smooth hv z).packed β).continuousAt.comp
      (f := fun z : Cell b => event v z)
      (Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)).continuousAt

end Until
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
