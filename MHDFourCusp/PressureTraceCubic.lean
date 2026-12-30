import MHDFourCusp.PressureTraceGeometry
import MHDFourCusp.PressureTraceTaylor

/-!
# A signed cube root on every singular fibre

The pressure label is measured from the terminal zero. The coefficient
of the cubic term in position is one sixth of the second longitudinal
derivative of J. The first derivative of the state is the normalized
right eigenvector, including the sign of the chosen family.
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

def Cubic (q : Chart) (X : Cell b → ℝ) (f e : Cell b → Q) (x : Cell b) :=
  0 < (e x).2.1.1 ∧ ∃ V ∈ 𝓝 (0:ℝ), V ⊆ interval x ∧ StrictMonoOn (X ∘ move x) V ∧
    ∃ U : ℝ → State, (∀ s ∈ V, U (X (move x s)) = (f (move x s)).1) ∧
      ∃ M > (0:ℝ), ∀ᶠ y in 𝓝[≠] (X x),
        CubeTrace.Expansion V (X ∘ move x) U 0 ((e x).2.1.1/6) M (f x).1
          (q.e.vector ((f x).1,(f x).2.1.2)) y

def fieldJ (f : Cell b → Q) (x : Cell b) (s : ℝ) := (f (move x s)).2.1.1
def fieldU (f : Cell b → Q) (x : Cell b) (s : ℝ) := (f (move x s)).1

namespace Until
variable (w : Until b q c Y)
include w

theorem spacingDerivative (hf : TendstoUniformly (values b q β) f (𝓝[<] b.stop))
    (hg : TendstoUniformly (values b q (normalIndex::β)) g (𝓝[<] b.stop))
    (hs : s ∈ interval x) : HasDerivAt (fieldJ f x) (fieldJ g x s) s :=
  spacingMap.hasFDerivAt.comp_hasDerivAt s (w.along hf hg hs)

theorem stateDerivative (hf : TendstoUniformly (values b q β) f (𝓝[<] b.stop))
    (hg : TendstoUniformly (values b q (normalIndex::β)) g (𝓝[<] b.stop))
    (hs : s ∈ interval x) : HasDerivAt (fieldU f x) (fieldU g x s) s :=
  (ContinuousLinearMap.fst ℝ State ((ℝ × PressureRows.Slopes) × State × (Fin 2 → State))).hasFDerivAt.comp_hasDerivAt s (w.along hf hg hs)

theorem cubic (h : Face b q c Y f v) (p : Geometry b q κ j) (a : Spatial b q X d e g₃)
    (hx : x ∈ zeros f) (l : Sobolev.Residue q x b.stop (f x) (v x)) :
    Cubic q X f e x := by
  have ht : interval x ∈ 𝓝 (0:ℝ) := isOpen_Ioo.mem_nhds (w.interior h p hx)
  have he : 0 < (e x).2.1.1 := p.curved.trans_le (w.curvature p a x)
  have hz : fieldJ f x 0 = 0 := by
    simpa only [fieldJ,move_zero] using (show (f x).2.1.1 = 0 from hx)
  have hp : 0 < fieldJ e x 0 := by simpa only [fieldJ,move_zero] using he
  have hc : ContinuousOn (fieldJ g₃ x) (interval x) :=
    a.last.snd.fst.fst.comp_continuousOn (move_cont x)
  have hu : ContinuousOn (fieldU e x) (interval x) :=
    a.curvature.fst.comp_continuousOn (move_cont x)
  obtain ⟨V,hV,hi,hm,U,hU,M,hM,hc'⟩ := TerminalTrace.trace (X := X ∘ move x)
    (J := fieldJ f x) (J₁ := fieldJ d x) (J₂ := fieldJ e x) (J₃ := fieldJ g₃ x)
    (Z := fieldU f x) (Z₁ := fieldU d x) (Z₂ := fieldU e x) ht
    (fun _ hs => w.graph h.limit a.position hs)
    (fun _ hs => w.spacingDerivative h.limit a.one hs)
    (fun _ hs => w.spacingDerivative a.one a.two hs)
    (fun _ hs => w.spacingDerivative a.two a.three hs)
    hc hz (fun r _ => h.nonneg (move x r)) hp
    (fun _ hs => w.stateDerivative h.limit a.one hs)
    (fun _ hs => w.stateDerivative a.one a.two hs) hu
  refine ⟨he,V,hV,hi,hm,U,hU,M,hM,?_⟩
  simpa only [Function.comp_apply,move_zero,fieldU,fieldJ,w.label a l] using hc'

end Until
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
