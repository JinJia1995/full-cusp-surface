import MHDFourCusp.GraphAgreement
import MHDFourCusp.GraphUniform
import MHDFourCusp.UnrestrictedSpacing

/-!
# Extension through an interior spacelike graph

The new solution is used only above the graph. Its own speed bound suffices
for the comparison. This avoids imposing an extra speed assumption on the
solution to be extended.
-/

set_option autoImplicit false
namespace MHDFourCusp.Regional
noncomputable section
open MHD PlaneRays PlaneFlow Filter Topology Set
open scoped ContDiff

variable {U V : PlaneRays.Profile} {T R : ℝ → ℝ} {G : Set State} {ε r : ℝ} {z : Point}

theorem slope_continuous (h : Slope R) : Continuous R := by
  apply LipschitzWith.continuous (K := 1/2)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  norm_num
  exact abs_sub_le_iff.mpr ⟨h x y,(abs_sub_comm y x) ▸ h y x⟩

def paste (R : ℝ → ℝ) (U V : PlaneRays.Profile) (p : Point) :=
  if p.1 ≤ R p.2 then U p else V p

theorem Regular.overlap (h : Regular T U ε) (hs : Slope R) (hp : ∀ x, 0 < R x)
    (v : GraphRestart.Solution G R (fun x => U (R x,x)) 1 r V)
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
    (fun y hy => h.physical y (hz.cone_subset h.slope hy.1))
    (fun y hy i => GraphRestart.safe_speed (v.state y (inside y hy)) i) v.trace

theorem Regular.below_open (h : Regular T U ε) (hz : Below T z) (ht : 0 < z.1) :
    ∀ᶠ y in 𝓝 z, Below T y := by
  filter_upwards [continuousAt_fst.tendsto.eventually (lt_mem_nhds ht),
    continuousAt_fst.eventually_lt ((slope_continuous h.slope).comp continuous_snd).continuousAt
      hz.2] with y h₁ h₂
  exact ⟨le_of_lt h₁,h₂⟩

theorem Regular.old_germ (h : Regular T U ε) (hs : Slope R) (hp : ∀ x, 0 < R x)
    (hi : ∀ x, R x < T x) (hr : 0 < r)
    (v : GraphRestart.Solution G R (fun x => U (R x,x)) 1 r V)
    (hz : z.1 ≤ R z.2) : paste R U V =ᶠ[𝓝 z] U := by
  have hc := ((slope_continuous hs).comp (@continuous_snd ℝ ℝ _ _)).continuousAt (x := z)
  rcases hz.lt_or_eq with hlt|he
  · filter_upwards [continuousAt_fst.eventually_lt hc hlt] with y hy
    exact if_pos (le_of_lt hy)
  · have ht : 0 < z.1 := he.symm ▸ hp _
    have hb : Below T z := ⟨ht.le,hz.trans_lt (hi _)⟩
    have hl : z.1 - R z.2 < r := by rw [he,sub_self]; exact hr
    filter_upwards [h.below_open hb ht,
      (continuousAt_fst.sub hc).eventually_lt continuousAt_const hl] with y hy hu
    exact h.overlap hs hp v hy hu

theorem Regular.extend (h : Regular T U ε) (hs : Slope R) (hp : ∀ x, 0 < R x)
    (hi : ∀ x, R x < T x) (hr : 0 < r)
    (v : GraphRestart.Solution G R (fun x => U (R x,x)) 1 r V) :
    Regular (fun x => R x + r) (paste R U V) ε := by
  have local_solution (z : Point) (hz : Below (fun x => R x+r) z) :
      PlaneEquations.SolutionAt 1 (paste R U V) z ∧
        ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (paste R U V) y := by
    rcases le_or_gt z.1 (R z.2) with hle|hlt
    · have hg := h.old_germ hs hp hi hr v hle
      have hb : Below T z := ⟨hz.1,hle.trans_lt (hi _)⟩
      refine ⟨MHD.FixedTime.transfer (h.physical z hb) hg,?_⟩
      filter_upwards [hg.eventuallyEq_nhds,h.smooth z hb] with y he hy
      exact hy.congr_of_eventuallyEq he
    · have hg : paste R U V =ᶠ[𝓝 z] V := by
        filter_upwards [((slope_continuous hs).comp continuous_snd).continuousAt.eventually_lt
          continuousAt_fst hlt] with y hy
        exact if_neg (not_le.mpr hy)
      have hu : |z.1 - R z.2| < r := by
        rw [abs_of_pos (sub_pos.mpr hlt),sub_lt_iff_lt_add']
        exact hz.2
      refine ⟨MHD.FixedTime.transfer (v.physical z hu) hg,?_⟩
      filter_upwards [hg.eventuallyEq_nhds] with y he
      exact v.smooth.contDiffAt.congr_of_eventuallyEq he
  refine ⟨?_,⟨fun x => add_pos (hp x) hr,?_⟩,
    fun z hz => (local_solution z hz).1,fun z hz => (local_solution z hz).2⟩
  · intro x y
    rw [add_sub_add_right_eq_sub]
    exact hs _ _
  · intro x
    simpa only [paste,if_pos (hp x).le] using h.datum.initial x

end
end MHDFourCusp.Regional
