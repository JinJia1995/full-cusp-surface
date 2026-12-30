import MHDFourCusp.GeneralGraphStep
import MHDFourCusp.GeneralPlaneStart
import MHDFourCusp.GraphPaste

/-!
# Restart and paste on a graph for the prescribed physical data

A patch has exactly the Cauchy trace, smooth local plane equations
and a positive spacelike roof. It carries no a priori bound.
The restart is identified with the incoming solution on the overlap
by the speed of the restarted solution alone.
-/

set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays PlaneFlow
open Regional (paste slope_continuous)
open PlaneEquations (SolutionAt)
open scoped ContDiff

theorem zone_safe : zone ⊆ GraphRestart.safe :=
  fun _ hu => ⟨hu.1,hu.2.1 0⟩

def Patch (b : ℝ) (φ : ℝ → State) (ε : ℝ) (T : ℝ → ℝ) (U : PlaneRays.Profile) : Prop :=
  Slope T ∧ (∀ x, 0 < T x) ∧
    (∀ x, U (0,x) = data b φ ε x) ∧
    (∀ z, Below T z → SolutionAt b U z) ∧
    (∀ z, Below T z → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U y)

def Reached (b : ℝ) (φ : ℝ → State) (ε : ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ T U, Patch b φ ε T U ∧ ∀ x, R x < T x

theorem graph_start {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {D : ℝ} (hb : ∀ p, b p ∈ fields)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p, ∃ r > (0:ℝ), ∃ U, Patch (b p) (φ p) ε (fun _ => r) U := by
  obtain ⟨e,he,start⟩ := plane_start_compact hb h hf hs
  filter_upwards [Ioo_mem_nhdsGT he] with ε he'
  intro p
  obtain ⟨r,hr,U,_,h₀,_,bg⟩ := start ε (Ioo_subset_Icc_self he') p
  exact ⟨r,hr,U,bg.slope,fun _ => hr,h₀,bg.physical,bg.smooth⟩

variable {φ : ℝ → State} {b ε r : ℝ} {T R : ℝ → ℝ} {U V : PlaneRays.Profile}
    {G : Set State} {z : Point}

theorem solution_congr (h : SolutionAt b U z) (he : V =ᶠ[𝓝 z] U) : SolutionAt b V z := by
  refine ⟨h.smooth.congr_of_eventuallyEq he,he.self_of_nhds.symm ▸ h.admissible,?_,?_⟩
  · filter_upwards [he,h.plane] with x hx hp
    rw [hx]
    exact hp
  · filter_upwards [he.eventuallyEq_nhds,h.system] with x hx hp
    rw [hx.fderiv_eq,hx.self_of_nhds]
    exact hp

theorem Patch.overlap (h : Patch b φ ε T U) (hs : Slope R) (hp : ∀ x, 0 < R x)
    (v : GraphRestart.Solution G R (fun x => U (R x,x)) b r V)
    (hz : Below T z) (hu : z.1 - R z.2 < r) :
    paste R U V z = U z := by
  unfold paste
  split
  · rfl
  rename_i hlt
  have inside (y) (hy : y ∈ between R z) : |y.1-R y.2| < r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
    exact (above_offset hs hy.1).trans_lt hu
  exact agree_above (slope_continuous hs) hp (le_of_not_ge hlt)
    (fun y hy => v.physical y (inside y hy))
    (fun y hy => h.2.2.2.1 y (hz.cone_subset h.1 hy.1))
    (fun y hy i => GraphRestart.safe_speed (v.state y (inside y hy)) i) v.trace

theorem Patch.old_germ (h : Patch b φ ε T U) (hs : Slope R) (hp : ∀ x, 0 < R x)
    (hi : ∀ x, R x < T x) (hr : 0 < r)
    (v : GraphRestart.Solution G R (fun x => U (R x,x)) b r V)
    (hz : z.1 ≤ R z.2) : paste R U V =ᶠ[𝓝 z] U := by
  have hc := ((slope_continuous hs).comp (@continuous_snd ℝ ℝ _ _)).continuousAt (x := z)
  rcases hz.lt_or_eq with hlt|he
  · filter_upwards [continuousAt_fst.eventually_lt hc hlt] with y hy
    exact if_pos (le_of_lt hy)
  · have ht : 0 < z.1 := he.symm ▸ hp _
    have hb : z.1 < T z.2 := hz.trans_lt (hi _)
    have hl : z.1 - R z.2 < r := by rw [he,sub_self]; exact hr
    filter_upwards [continuousAt_fst.tendsto.eventually (lt_mem_nhds ht),
      continuousAt_fst.eventually_lt ((slope_continuous h.1).comp continuous_snd).continuousAt hb,
      (continuousAt_fst.sub hc).eventually_lt continuousAt_const hl] with y ht' hy hu
    exact h.overlap hs hp v ⟨le_of_lt ht',hy⟩ hu

theorem Patch.extend (h : Patch b φ ε T U) (hs : Slope R) (hp : ∀ x, 0 < R x)
    (hi : ∀ x, R x < T x) (hr : 0 < r)
    (v : GraphRestart.Solution G R (fun x => U (R x,x)) b r V) :
    Patch b φ ε (fun x => R x + r) (paste R U V) := by
  have local_solution (z : Point) (hz : Below (fun x => R x+r) z) :
      SolutionAt b (paste R U V) z ∧
        ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (paste R U V) y := by
    rcases le_or_gt z.1 (R z.2) with hle|hlt
    · have hg := h.old_germ hs hp hi hr v hle
      have hb : Below T z := ⟨hz.1,hle.trans_lt (hi _)⟩
      refine ⟨solution_congr (h.2.2.2.1 z hb) hg,?_⟩
      filter_upwards [hg.eventuallyEq_nhds,h.2.2.2.2 z hb] with y he hy
      exact hy.congr_of_eventuallyEq he
    · have hg : paste R U V =ᶠ[𝓝 z] V := by
        filter_upwards [((slope_continuous hs).comp continuous_snd).continuousAt.eventually_lt
          continuousAt_fst hlt] with y hy
        exact if_neg (not_le.mpr hy)
      have hu : |z.1 - R z.2| < r := by
        rw [abs_of_pos (sub_pos.mpr hlt),sub_lt_iff_lt_add']
        exact hz.2
      refine ⟨solution_congr (v.physical z hu) hg,?_⟩
      filter_upwards [hg.eventuallyEq_nhds] with y he
      exact v.smooth.contDiffAt.congr_of_eventuallyEq he
  refine ⟨?_,fun x => add_pos (hp x) hr,?_,
    fun z hz => (local_solution z hz).1,fun z hz => (local_solution z hz).2⟩
  · intro x y
    rw [add_sub_add_right_eq_sub]
    exact hs _ _
  · intro x
    simpa only [paste,if_pos (hp x).le] using h.2.2.1 x

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.graph_start
#print axioms MHDFourCusp.MHD.General.Patch.extend
