import MHDFourCusp.PressureTracePrefix
import MHDFourCusp.PressureCriterion

/-!
# Supplying a closed prefix for the terminal trace

Only Y needs to be the same on different prefixes. In particular
there is no differentiability assumption on the spatial minimum
and no prior bound on the energy at intermediate times.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Closing
open Cusp Set
open PressureRows (Chart Eigen)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (sliceSup energy damping augmented vol EndSigns bigBound CollarData)
open LowerMatrix (Prepared)
open scoped ContDiff

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {V S δ₁ B C j J₀ T A I E Z O : ℝ}


open LowerMatrix (Plan Profile Exterior)
variable {η κ ε ν₀ Δ X Y W F : ℝ}


namespace Constants
variable (k : Constants q.e u r R D c₀ K δ₁ M H V L S j N)


theorem trace_prefix (g : Recovery.Bounds q.e u r R δ₁ B M H C K)
    (h : Tube b q cut u r R D c₀) (a : Bounds b q cut ν δ c L)
    (hs : Recovery.Small b q δ₁) (e : EndSigns b q V)
    (p : k.Design κ ν₀ Δ) (hc : κ*ε ≤ c) (hu : ε ≤ 1)
    (hη : 0 < η) (hj : Exterior b q (Δ*ε^2) (η*ε^4))
    (emb : Sobolev.Embeds b O) (hO : 0 ≤ O)
    (hw : Collar b q N j A) (hi : Hierarchy.sliceBound b q N I b.start) (hE : 0 ≤ E)
    (hS : Sobolev.constant b O A (Hierarchy.constant M H * E) Z ≤ S)
    (scale : ShortStrip.Scale (μ b q) b.start c₀ W F ε)
    (hx : k.baseLoad b c η ν₀ A E ≤ X)
    (hy : Sobolev.factor b O A (Hierarchy.constant M H * E) ≤ Y)
    (he : Hierarchy.constant M H * Hierarchy.input b N I b.start +
      ShortStrip.high W F X ε < E)
    (hl : I + ShortStrip.low W F Y ε ≤ Z) :
    TerminalTrace.Controlled b q c₀ Y := by
  obtain ⟨_,_,hb⟩ := k.criterion g h a hs e p hc hu hη hj emb hO hw hi hE hS scale hx hy he hl
  exact ⟨cut,u,r,R,D,A,Hierarchy.constant M H * E,O,N,h,k.order,emb,hO,
    fun _ ht => hw.sob ht,fun t ht => (hb t ht).2,hy⟩

end Constants
end MHDFourCusp.MHD.PressureWord.Closing
end
