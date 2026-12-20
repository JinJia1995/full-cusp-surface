import FullCuspOutcome

/-!
# The first singular slice in physical time

The incoming clock t − T(y) detects every cusp. To recover the singular
points at the first time one must also test unboundedness in ordinary
backward time neighborhoods. A comparison of the two clocks suffices.
-/

namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}
open FullAtlas Branch
open scoped ContDiff

variable {K ν C : ℝ} {W : Set E}

open Chain TerminalUpgrade

variable {U : Space 2 → E} {R : Y 2 → ℝ} {Z : Chart U R} {H : Set E} {ε : ℝ}

theorem Formation.first_slice (h : Formation A D Ω f w x₀ ℓ J H ν C ε Z)
    {t₀ : ℝ} (first : IsLeast (range R) t₀) (x : ℝ) (y : Y 2) :
    PhysicalGradientSingular (time 2) (spatialGradSize U) t₀ (event t₀ x y) ↔
      R y = t₀ ∧ x = Z.location y := by
  have least (z) : t₀ ≤ R z := first.2 (mem_range_self z)
  have pos : 0 < t₀ := by
    obtain ⟨z,hz⟩ := first.1
    exact hz ▸ h.solution.positive z
  constructor
  · intro sing
    have hit : R y = t₀ := by
      by_contra miss
      have earlier := (least y).lt_of_ne (Ne.symm miss)
      have hp : event t₀ x y ∈ Overlap.domain R := by
        simpa only [Overlap.domain,mem_setOf_eq,transverse_event,time_event]
          using And.intro pos.le earlier
      have reg := h.solution.classical
      have loc := reg.smooth.contDiffAt
        (Overlap.domain_nhds reg.top hp (by simpa only [time_event] using pos))
      have hg : ContinuousAt (spatialGradSize U) (event t₀ x y) :=
        tendsto_finset_sum _ fun i _ => by
          have ev : Continuous (fun L : Space 2 →L[ℝ] E => ‖L (e (some i))‖) :=
            (continuous_id.clm_apply continuous_const).norm
          exact (ev.tendsto _).comp (loc.fderiv_right (m := 0) (by simp)).continuousAt
      obtain ⟨r,hr,bd⟩ := Metric.eventually_nhds_iff.mp
        (hg.eventually_lt continuousAt_const (lt_add_one _))
      obtain ⟨p,near,_,high⟩ := sing r hr 1 one_pos (spatialGradSize U (event t₀ x y)+1)
      exact (not_lt_of_ge (bd near).le) high
    refine ⟨hit,?_⟩
    apply ((h.fiber y).1 x).mp
    rw [hit]
    intro r hr d hd M
    have ge : 0-d < clock R (event t₀ x y) := by
      rw [clock_event,hit,sub_self]
      linarith
    obtain ⟨ρ,hρ,near⟩ := Metric.eventually_nhds_iff.mp
      (continuousAt_const.eventually_lt (continuous_clock Z.top).continuousAt ge)
    obtain ⟨p,dist,t,large⟩ := sing (min r ρ) (lt_min hr hρ) d hd M
    exact ⟨p,dist.trans_le (min_le_left _ _),
      ⟨near (dist.trans_le (min_le_right _ _)),sub_neg.mpr (t.2.trans_le (least _))⟩,large⟩
  · rintro ⟨rfl,rfl⟩
    apply physicalGradientSingular_of_path (Z.path_limit y)
    · simpa only [Function.comp_def,Chart.path,time_event] using
        (show Tendsto (fun t : ℝ => t) (𝓝[<] (R y)) (𝓝[<] (R y)) from tendsto_id)
    · apply tendsto_atTop_mono (fun t => spatialGradSize_ge_longitudinal U (Z.path y t))
      exact Z.path_blowup y

end
end Cusp.FullClock

#print axioms Cusp.FullClock.Formation.first_slice
