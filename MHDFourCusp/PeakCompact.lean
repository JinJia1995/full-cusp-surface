import MHDFourCusp.PeakStable

/-!
# Uniform consequences of vanishing velocity on a compact family
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] {V : I → ℝ → ℝ} {D δ : ℝ}

theorem uniform_zero [CompactSpace I] {good : I → Prop}
    (hc : ∀ x, Continuous (fun s => V s x))
    (hz : ∀ s, V s = 0 → ∀ᶠ t in 𝓝 s, good t) :
    ∃ δ > (0:ℝ), ∀ s, (∀ x, |V s x| ≤ δ) → good s := by
  let P (k : Set I) := ∃ δ > (0:ℝ), ∀ s ∈ k, (∀ x, |V s x| ≤ δ) → good s
  suffices h : P univ by
    obtain ⟨a,b,c⟩ := h
    exact ⟨a,b,fun s => c s (mem_univ s)⟩
  apply isCompact_univ.induction_on (p := P)
  · exact ⟨1,one_pos,fun _ hs => False.elim hs⟩
  · rintro _ _ inc ⟨a,b,c⟩
    exact ⟨a,b,fun s hs => c s (inc hs)⟩
  · rintro _ _ ⟨a,b,c⟩ ⟨d,e,f⟩
    refine ⟨min a d,lt_min b e,?_⟩
    rintro s (hs|hs) g
    · exact c s hs (fun x => (le_min_iff.mp (g x)).1)
    · exact f s hs (fun x => (le_min_iff.mp (g x)).2)
  intro s _
  rw [nhdsWithin_univ]
  by_cases h : V s = 0
  · exact ⟨{t | good t},hz s h,1,one_pos,fun _ ht _ => ht⟩
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  have pos := abs_pos.mpr (show V s x ≠ 0 from hx)
  have g : ∀ᶠ t in 𝓝 s, |V s x|/2 < |V t x| :=
    continuousAt_const.eventually_lt (hc x).abs.continuousAt (half_lt_self pos)
  exact ⟨_,g,_,half_pos pos,fun _ ht k => (not_lt_of_ge (k x) ht).elim⟩

/-- Smooth profiles with a common support bound and joint continuity
of every spatial derivative, including the zeroth derivative. -/
structure SmoothFamily (V : I → ℝ → ℝ) (D : ℝ) : Prop where
  smooth : ∀ s, ContDiff ℝ ∞ (V s)
  outer : ∀ s x, D < |x| → V s x = 0
  jets : ∀ n, Continuous fun z : I × ℝ => iteratedDeriv n (V z.1) z.2

theorem SmoothFamily.eval (h : SmoothFamily V D) (x : ℝ) :
    Continuous (fun s => V s x) := by
  simpa only [iteratedDeriv_zero,Function.comp_def,id] using
    (h.jets 0).comp (continuous_id.prodMk (continuous_const (y := x)))

theorem SmoothFamily.low (h : SmoothFamily V D) (r : ℝ) :
    IsClosed {s | ∀ x, |V s x| ≤ r} := by
  rw [setOf_forall]
  exact isClosed_iInter fun x => isClosed_le (h.eval x).abs continuous_const

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.uniform_zero
#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.eval
#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.low
