import MHDFourCusp.TiltedActualCoreTrace
import StripNorm

/-! Bounds at labelled points become actual derivatives of the
physical trace on a fixed tilted cut. A point in a covered physical
window may choose any label representing it; the bound is uniform in
that choice and ultimately in the six spatial words. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace
open Cusp Set Filter
open GraphVector (Space event)
open PressureRows (Chart D label db)
open Divergence (Field dt)
open scoped ContDiff Topology

private abbrev es (i : Fin 3) : Space := Pi.single i 1

private theorem event_hasFDerivAt (s : ℝ) (x : Space) :
    HasFDerivAt (event s) (Cartesian.spatial 2) x :=
  (Cartesian.spatial 2).hasFDerivAt.const_add (s • dt)

/-- All words are evaluated at one chosen graph-clock time. This
version is local: it does not require extending a physical solution
smoothly over the artificial exterior. -/
theorem spatial_event_words {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {s : ℝ} {x : Space}
    (hf : ContDiffAt ℝ ∞ f (event s x)) (α : List (Fin 3)) :
    Chain.mixed es α (f ∘ event s) x = jet (α.map some) f (event s x) := by
  induction α generalizing f with
  | nil => rfl
  | cons j α ih =>
    have hnear := (event_hasFDerivAt s x).continuousAt.tendsto.eventually (Entry.diff_near hf)
    have h : Chain.directional es j (f ∘ event s) =ᶠ[𝓝 x] step (some j) f ∘ event s := by
      filter_upwards [hnear] with y hy
      change fderiv ℝ (f ∘ event s) y (es j) = fderiv ℝ f (event s y) (Cartesian.e (some j))
      rw [(hy.hasFDerivAt.comp y (event_hasFDerivAt s y)).fderiv,
        ContinuousLinearMap.comp_apply,Cartesian.spatial_single]
    rw [Chain.mixed_cons,(Germ.mixed_eventuallyEq es α h).self_of_nhds,List.map_cons,jet_cons]
    exact ih (step_smooth hf (some j))

theorem clockMap_graph_position (q : Chart) (a : ℝ) (g : Point → ℝ)
    (hn : ∀ x (r : ℝ), g (x+r • db) = g x) (z : Point) :
    clockMap a g (map (q.Φ ∘ clockMap a g) z) = q.graph (clockMap a g z) := by
  let r := q.Φ (clockMap a g z)-label z
  change clockMap a g (z+r • db) = q.graph (clockMap a g z)
  rw [clockMap_shift_normal a g hn z r]
  unfold Chart.graph
  rw [clockMap_long]

/-- This is the raw (unscaled) trace of the original physical field,
on the physical points selected from an actual old pressure window. -/
theorem uniform_actual_trace_words {I : Type} (q : I → Chart)
    (a s : I → ℝ) (g : I → Point → ℝ) (z : I → Point) (x : I → Space)
    (old : I → Field) (m M : ℝ) (hm : 0 < m)
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hn : ∀ i y (r : ℝ), g i (y+r • db) = g i y)
    (hflat : ∀ i, D db (g i) (z i) = 0)
    (hs : ∀ i, Smooth (q i) (clockMap (a i) (g i) (z i)))
    (hJ : ∀ i, (q i).J (clockMap (a i) (g i) (z i)) ∈ Icc m M)
    (hX : SmoothJetBound z 6 (fun i => (q i).Φ ∘ clockMap (a i) (g i)))
    (hU : SmoothJetBound z 6 (fun i => (q i).U ∘ clockMap (a i) (g i)))
    (hMap : ∀ i, map ((q i).Φ ∘ clockMap (a i) (g i)) (z i) = event (s i) (x i))
    (hOld : ∀ i, (q i).u =ᶠ[𝓝 ((q i).graph (clockMap (a i) (g i) (z i)))] old i) :
    ∃ C ≥ (0:ℝ), ∀ i (α : List (Fin 3)), α.length ≤ 6 →
      ‖Chain.mixed es α
        (fun y => old i (event (a i+s i*g i (event (s i) y)) y)) (x i)‖ ≤ C := by
  let N : Finset (List (Fin 3)) := StripNorm.words (Fin 3) 6
  let f (i : I) := (q i).u ∘ clockMap (a i) (g i)
  let O (i : I) := fun y => old i (event (a i+s i*g i (event (s i) y)) y)
  have hpos (i : I) : clockMap (a i) (g i) (event (s i) (x i)) =
      (q i).graph (clockMap (a i) (g i) (z i)) := by
    rw [← hMap]
    exact clockMap_graph_position (q i) (a i) (g i) (hn i) (z i)
  have hf (i : I) : ContDiffAt ℝ ∞ (f i) (event (s i) (x i)) := by
    have h := (hs i).physical
    rw [← hpos] at h
    exact h.comp _ (clockMap_smooth (a i) (hg i)).contDiffAt
  have he (i : I) : f i ∘ event (s i) =ᶠ[𝓝 (x i)] O i := by
    have h := hOld i
    rw [← hpos] at h
    have hκ := (clockMap_smooth (a i) (hg i)).continuous.continuousAt.tendsto.comp
      (event_hasFDerivAt (s i) (x i)).continuousAt.tendsto
    filter_upwards [hκ.eventually h] with y hy
    change (q i).u (clockMap (a i) (g i) (event (s i) y)) = O i y
    rw [show O i y = old i (clockMap (a i) (g i) (event (s i) y)) by
      rw [clockMap_event]]
    exact hy
  have hα (α : List (Fin 3)) (ha : α ∈ N) :
      Bound (fun i => Chain.mixed es α (O i) (x i)) := by
    have H := actual_affine_core_words q a g z 6 hm hg hn hflat hs hJ hX hU α
      (StripNorm.mem_words.mp ha)
    apply H.congr
    intro i
    rw [hMap,← spatial_event_words (hf i) α]
    exact (Germ.mixed_eventuallyEq es α (he i)).self_of_nhds
  obtain ⟨C,hC,hub⟩ := Bound.uniform_finite N
    (fun α i => Chain.mixed es α (O i) (x i)) hα
  exact ⟨C,hC,fun i α ha => hub α (StripNorm.mem_words.mpr ha) i⟩

end MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace.uniform_actual_trace_words
