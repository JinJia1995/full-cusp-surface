import MHDFourCusp.GeneralPlaneLift
import MHDFourCusp.GeneralCanonical

/-!
# Plane regularity inside a single greatest three-dimensional solution

A local graph witnessing coverage may extend beyond the interval on
which its state is small. Intersect it with a horizontal slab first.
A single greatest solution then contains every such restricted patch.
The equality of germs gives the full derivatives, including both
transverse directions.
-/
set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp FullBoundary Set Filter Topology
open FullAtlas (event)
open FullCover (Angles)
open Cartesian (time e)
open PlaneFlow (Below Point)
open PlaneRays (Profile)
open Regional (planeLift planeProj planeProj_event planeLift_event planeProj_trans)
open scoped ContDiff

variable {b ε r B : ℝ} {φ : ℝ → State} {R : ℝ → ℝ} {U : Profile} {W : Set State}

theorem Patch.trim (h : Patch b φ ε R U) (hb : 0 < B) :
    Patch b φ ε (fun x => min (R x) B) U := by
  have sub (z) (hz : Below (fun x => min (R x) B) z) : Below R z :=
    ⟨hz.1,(lt_min_iff.mp hz.2).1⟩
  refine ⟨?_,fun x => lt_min (h.2.1 x) hb,h.2.2.1,
    fun z hz => h.2.2.2.1 _ (sub z hz),fun z hz => h.2.2.2.2 _ (sub z hz)⟩
  intro x y
  rw [sub_le_iff_le_add,add_min]
  exact le_min ((min_le_left _ _).trans (sub_le_iff_le_add.mp (h.1 x y)))
    ((min_le_right _ _).trans (le_add_of_nonneg_left (by positivity)))

def Live (d : Development (Cauchy.problem W (cauchyDatum b φ ε 0)))
    (z : Point) : Prop :=
  ∃ v : State, ∀ y : Angles, event z.1 z.2 y ∈ d.dom ∧ d.sol (event z.1 z.2 y) = v ∧
    (0 < z.1 → ContDiffAt ℝ ∞ d.sol (event z.1 z.2 y) ∧
      ∀ j : Fin 2, fderiv ℝ d.sol (event z.1 z.2 y) (e (some j.succ)) = 0)

variable {d : Development (Cauchy.problem W (cauchyDatum b φ ε 0))}

theorem Patch.live (h : Patch b φ ε R U) (hb : b ∈ fields)
    (safe : Slab.Safe r) (sub : Metric.ball (background b) r ⊆ W) (great : Greatest d)
    (cost : ∀ z, Below R z → U z ∈ Metric.ball (background b) r)
    {z : Point} (hz : Below R z) : Live d z := by
  let f := Slab.enlarge sub ((h.lift cost).development (safe.cone hb).1 h.admissible)
  obtain ⟨live,agree⟩ := great f
  refine ⟨U z,?_⟩
  intro y
  let p := event z.1 z.2 y
  have proj : planeProj p = z := planeProj_event _ _ _
  have here : p ∈ f.dom := show Below R (planeProj p) by rwa [proj]
  have eq : d.sol p = planeLift U p := agree here
  refine ⟨live here,eq.trans (congrArg U proj),?_⟩
  intro ht
  have pos : 0 < time 2 p := by simpa only [p,FullAtlas.time_event] using ht
  have near : d.sol =ᶠ[𝓝 p] planeLift U :=
    eventually_of_mem (f.nhds_of_pos here pos) (fun _ h' => agree h')
  have sm : ContDiffAt ℝ ∞ U (planeProj p) := (h.2.2.2.2 (planeProj p) here).self_of_nhds
  refine ⟨(sm.comp p planeProj.contDiff.contDiffAt).congr_of_eventuallyEq near,?_⟩
  intro j
  change fderiv ℝ d.sol p _ = 0
  rw [near.fderiv_eq,planeLift,fderiv_comp p (sm.differentiableAt (by simp))
    planeProj.differentiableAt,planeProj.fderiv,ContinuousLinearMap.comp_apply,
    planeProj_trans,map_zero]

def SmallUntil (b : ℝ) (φ : ℝ → State) (ε r B : ℝ) : Prop :=
  ∀ R U, Patch b φ ε R U → ∀ z, Below R z → z.1 < B → U z ∈ Metric.ball (background b) r

theorem SmallUntil.live (small : SmallUntil b φ ε r B) (hb : b ∈ fields)
    (safe : Slab.Safe r) (sub : Metric.ball (background b) r ⊆ W) (great : Greatest d)
    {z : Point} (hz : covered b φ ε z) (lt : z.1 < B) : Live d z := by
  obtain ⟨R,U,h,hz⟩ := hz
  apply (h.trim (hz.1.trans_lt lt)).live hb safe sub great _ (show Below (fun x => min (R x) B) z from
    ⟨hz.1,lt_min hz.2 lt⟩)
  exact fun p hp => small R U h p ⟨hp.1,(lt_min_iff.mp hp.2).1⟩ (lt_min_iff.mp hp.2).2

theorem small_until {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {D A s L : ℝ}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D*17 < A) (ht : 4*A < s) (hl : 0 ≤ L) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p, SmallUntil (b p) (φ p) ε r (L/ε) := by
  obtain ⟨C,_,all⟩ := regular_estimates hb hc h hf hd hs 0 (n := 3) (by decide)
    (A := A) (by norm_num; exact ha) ht hl
  have near : ∀ᶠ ε in 𝓝 (0:ℝ), C*ε < r :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa using hr)
  filter_upwards [all,near.filter_mono nhdsWithin_le_nhds] with ε fee le p R U v z hz len
  rw [Metric.mem_ball,dist_eq_norm]
  exact (fee p R U v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 z hz len.le).1.trans_lt le

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Patch.trim
#print axioms MHDFourCusp.MHD.General.Patch.live
#print axioms MHDFourCusp.MHD.General.SmallUntil.live
#print axioms MHDFourCusp.MHD.General.small_until
