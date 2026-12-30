import MHDFourCusp.PressureTraceLine
import MHDFourCusp.PressureTracePosition

/-!
# Terminal geometry from estimates before the last face

The position and the first three jets in the direction of the label
converge on the full period cell. A lower curvature bound and a
positive spacing at the two ends place all zeros in the interior.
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

def first : Word := [normalIndex]
def second : Word := normalIndex :: first
def third : Word := normalIndex :: second

structure Geometry (b : Box) (q : Chart) (κ j : ℝ) : Prop where
  curved : 0 < κ
  positive : 0 < j
  lower : ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, κ ≤ Hierarchy.curvature q (event t x)
  edges : ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, x.val 0 = b.lo 0 ∨ x.val 0 = b.hi 0 →
    j ≤ level b q t x

structure Spatial (b : Box) (q : Chart) (X : Cell b → ℝ) (d e g₃ : Cell b → Q) : Prop where
  position : TendstoUniformly (fun t (x : Cell b) => q.Φ (event t x)) X (𝓝[<] b.stop)
  bound : ∃ C ≥ (0:ℝ), ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b,
    ‖X x - q.Φ (event t x)‖ ≤ C * (b.stop-t)
  cont : Continuous X
  one : TendstoUniformly (values b q first) d (𝓝[<] b.stop)
  two : TendstoUniformly (values b q second) e (𝓝[<] b.stop)
  three : TendstoUniformly (values b q third) g₃ (𝓝[<] b.stop)
  next : Continuous d
  curvature : Continuous e
  last : Continuous g₃

namespace Until
variable (w : Until b q c Y)
include w

theorem spatial (hr : NormalRows.Region (symbols q.e) K W)
    (hk : ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, state q (event t x) ∈ K) :
    ∃ X d e g₃, Spatial b q X d e g₃ := by
  obtain ⟨X,C,hC,hx,hp,hb⟩ := w.position_rate hr hk
  obtain ⟨d,hd,h₁,_⟩ := w.trace (β := first) (by decide)
  obtain ⟨e,he,h₂,_⟩ := w.trace (β := second) (by decide)
  obtain ⟨g,hg,h₃,_⟩ := w.trace (β := third) (by decide)
  exact ⟨X,d,e,g,hp,⟨C,hC,hb⟩,hx,h₁,h₂,h₃,hd,he,hg⟩

theorem interior (h : Face b q c Y f v) (p : Geometry b q κ j)
    (hx : x ∈ zeros f) : (0:ℝ) ∈ interval x := by
  have hn (he : x.val 0 = b.lo 0 ∨ x.val 0 = b.hi 0) : False := by
    have hl : j ≤ (f x).2.1.1 := ge_of_tendsto
      (h.limit.tendsto_at x).snd_nhds.fst_nhds.fst_nhds
      (eventually_of_mem (Ico_mem_nhdsLT w.before) (fun t ht => p.edges t ht x he))
    exact (not_le.mpr p.positive) (hl.trans_eq hx)
  exact ⟨sub_neg.mpr (lt_of_le_of_ne (x.property.1 0) (fun hh => hn (.inl hh.symm))),
    sub_pos.mpr (lt_of_le_of_ne (x.property.2 0) (fun hh => hn (.inr hh)))⟩

theorem curvature (p : Geometry b q κ j) (h : Spatial b q X d e g₃)
    (x : Cell b) : κ ≤ (e x).2.1.1 := by
  refine ge_of_tendsto (h.two.tendsto_at x).snd_nhds.fst_nhds.fst_nhds ?_
  filter_upwards [Ico_mem_nhdsLT w.before] with t ht
  change κ ≤ spacingMap (jet second (state q) (event t x))
  rw [← jet_linear (w.smooth ht x).packed]
  exact p.lower t ht x

theorem label (a : Spatial b q X d e g₃)
    (h : Sobolev.Residue q x b.stop (f x) (v x)) :
    (d x).1 = q.e.vector ((f x).1,(f x).2.1.2) := by
  refine tendsto_nhds_unique_of_eventuallyEq (a.one.tendsto_at x).fst_nhds h.label ?_
  filter_upwards [Ico_mem_nhdsLT w.before] with t ht
  exact (jet_linear (w.smooth ht x).packed (ContinuousLinearMap.fst ℝ State _) first).symm

end Until
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
