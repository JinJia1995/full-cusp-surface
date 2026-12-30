import MHDFourCusp.PeakJets

/-!
# Stability of the four compression tests at equal leading times
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

theorem separation : ∃ η > (0:ℝ),
    ∀ T : Family → ℝ, (∀ i, dist (T i) τ₀ < η) →
    ∀ i j, i ≠ j → 2*|T i-T j| < |c b₀ i*T i-c b₀ j*T j| := by
  let t : Family → ℝ := fun _ => τ₀
  have ev (i : Family) : Continuous (fun s : Family → ℝ => s i) := continuous_apply i
  have e : ∀ᶠ s in 𝓝 t, ∀ i j, i ≠ j →
      2*|s i-s j| < |c b₀ i*s i-c b₀ j*s j| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases ne : i = j
    · exact Eventually.of_forall fun _ h => (h ne).elim
    have h := bump.separated critical_mem i j ne
    rw [origin,origin] at h
    have g : ∀ᶠ s in 𝓝 t, 2*|s i-s j| < |c b₀ i*s i-c b₀ j*s j| :=
      (continuous_const.mul ((ev i).sub (ev j)).abs).continuousAt.eventually_lt
        (((continuous_const.mul (ev i)).sub (continuous_const.mul (ev j))).abs.continuousAt) h
    exact g.mono fun _ ht _ => ht
  obtain ⟨η,hη,ok⟩ := Metric.mem_nhds_iff.mp e
  exact ⟨η,hη,fun T h => ok (Metric.mem_ball.mpr ((dist_pi_lt_iff hη).mpr h))⟩

theorem stable {η : ℝ} (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ V, ContDiff ℝ ∞ V → HasCompactSupport V → Small 3 δ V →
      ∃ a τ, InitialTest (background b₀) (data V) a τ ∧
        ∀ i, dist (a i) (a₀ i) < η ∧ dist (τ i) τ₀ < η := by
  obtain ⟨D,_,hs⟩ := support_radius bump.plane
  obtain ⟨r,hr,gap⟩ := separation
  choose d hd run using fun i => Prescribed.stable_minimum (minimum i)
    (D := D) (fun _ hx => compression_supported bump.plane hs b₀ i hx) (lt_min hη hr)
  obtain ⟨z,hz,le⟩ := Prescribed.common_radius d hd
  obtain ⟨e,he,near⟩ := Prescribed.near_compressions b₀ hz
  obtain ⟨δ,hδ,close⟩ := pair_small he
  refine ⟨δ,hδ,?_⟩
  intro V hv sv small
  have hp : PlaneProfile (data V) := Prescribed.pair_plane Bump.smooth hv Bump.compact sv
  have n := near _ _ bump.plane hp (close V hv small)
  have g (i : Family) : ContDiff ℝ ∞ (P V i) :=
    contDiff_const.mul (contDiff_infty_iff_deriv.mp
      ((magnetosonicRow i (background b₀)).contDiff.comp hp.1)).2
  choose a τ h using fun i => run i _ (g i)
    (fun x => ⟨(n i x).1.trans_le (le i),(n i x).2.trans_le (le i)⟩)
  refine ⟨a,τ,?_,fun i => ⟨(lt_min_iff.mp (h i).2.1).1,(lt_min_iff.mp (h i).2.2).1⟩⟩
  exact ⟨(bump.initial critical_mem).domain,hp,fun i => (h i).1.negative,fun i => (h i).1.strict,
    fun i => (h i).1.critical,fun i => (h i).1.curvature,fun i => (h i).1.time,
    gap τ (fun i => (lt_min_iff.mp (h i).2.2).2)⟩

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.separation
#print axioms MHDFourCusp.MHD.General.OnePeak.stable
