import MHDFourCusp.TiltedNativePhysicalFirst
import MHDFourCusp.TiltedNativeAttachFamily

/-! The native jet drift is inherited by the old maximal physical
solution. Value and first-jet equality at the cut follow by a
one-sided limit of the attached interior germs. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullBoundary Set Filter
open Divergence (Point)
open PressureWord (Index Word step jet_congr)
open scoped ContDiff Topology

private theorem first_germ_at_vertical_edge {U V : Divergence.Field}
    (a τ : ℝ) (x : Space) (hτ : 0 < τ)
    (hu : ContDiffAt ℝ 1 U (event a x)) (hv : ContDiffAt ℝ 1 V (event a x))
    (h : ∀ t ∈ Ioo (0:ℝ) τ, U =ᶠ[𝓝 (event (t+a) x)] V) :
    U (event a x) = V (event a x) ∧
    ∀ j : Index, step j U (event a x) = step j V (event a x) := by
  let p := fun t : ℝ => event (t+a) x
  have hp : Continuous p := ((continuous_id.add continuous_const).smul continuous_const).add continuous_const
  have hp0 : p 0 = event a x := by simp [p]
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 τ := Ioo_mem_nhdsGT hτ
  have hc : ContinuousAt p 0 := hp.continuousAt
  rw [← hp0] at hu hv
  have concl {f g : Point → State} (hf : ContinuousAt f (p 0)) (hg : ContinuousAt g (p 0))
      (he : ∀ t ∈ Ioo (0:ℝ) τ, f (p t) = g (p t)) : f (p 0) = g (p 0) := by
    have hf' : Tendsto (f ∘ p) (𝓝[>] (0:ℝ)) (𝓝 (f (p 0))) :=
      (ContinuousAt.comp (g := f) (f := p) hf hc).tendsto.mono_left nhdsWithin_le_nhds
    have hg' : Tendsto (g ∘ p) (𝓝[>] (0:ℝ)) (𝓝 (g (p 0))) :=
      (ContinuousAt.comp (g := g) (f := p) hg hc).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hf' (hg'.congr' (ht.mono fun t hx => (he t hx).symm))
  rw [← hp0]
  refine ⟨concl hu.continuousAt hv.continuousAt (fun t ht => (h t ht).self_of_nhds),?_⟩
  intro j
  have hUt : ContinuousAt (step j U) (p 0) :=
    ((hu.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt
  have hVt : ContinuousAt (step j V) (p 0) :=
    ((hv.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt
  exact concl hUt hVt (fun t ht => (jet_congr (h t ht) [j]).self_of_nhds)

/-- Actual physical first jets, with one restart time independent of
the cut or normal position on the full raised plateau. -/
theorem uniform_attached_physical_first_drift :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I : Type} {datum : Cauchy.Datum}
      (u : Development (Cauchy.problem Ω datum)) (hu : Greatest u)
      (E d : ℝ) (hE : 0 ≤ E) (hd : 0 < d)
      (R T : I → Space → ℝ) (g : I → Datum),
      (∀ i, AttachDatum datum u (Metric.closedBall rest ρ) E d (R i) (T i) (g i)) →
      ∃ C ≥ (0:ℝ), ∃ τ > 0,
      ∀ i x (t : ℝ), T i x-R i x = d → t ∈ Ioc 0 τ →
        let p₀ := event (R i x) x
        let p := event (t+R i x) x
        p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧ ‖u.sol p-u.sol p₀‖ ≤ C*t ∧
          ∀ j : Index, ‖step j u.sol p-step j u.sol p₀‖ ≤ C*t := by
  obtain ⟨ρ,hρ,hBall,attach⟩ := uniform_native_attach_family
  refine ⟨ρ,hρ,hBall,?_⟩
  intro I datum u hu E d hE hd R T g hDat
  obtain ⟨r,hr,K,hK,hKd,E',hE',θ,hθ,hθ₁,hθd,hattach⟩ := attach u hu E d hE hd R T g hDat
  choose F hF hG using hattach
  obtain ⟨C,hC,hDrift⟩ := uniform_decoded_first_drift hK hKd r E' hE' R g F hF
    (fun i => (hDat i).smoothCut) (fun i => (hDat i).cutSlope)
  let τ := θ*d/2
  have hτ : 0 < τ := by positivity
  have hθτ : τ < θ*d := half_lt_self (mul_pos hθ hd)
  refine ⟨C,hC,τ,hτ,?_⟩
  intro i x t hgap ht
  let V := decode (R i) (F i)
  let p₀ := event (R i x) x
  let p := fun t : ℝ => event (t+R i x) x
  have hreach (v : ℝ) (hv : v ∈ Ioo 0 (θ*d)) :
      p v ∈ u.dom ∧ u.sol =ᶠ[𝓝 (p v)] V := by
    have hp : Cartesian.spaceProj 2 (p v) = x := by
      have hzero : Cartesian.spaceProj 2 Divergence.dt = 0 := by
        funext j
        simp [Cartesian.spaceProj,Divergence.dt,Cartesian.e]
      simp [p,event,map_add,map_smul,hzero]
    refine hG i (p v) ?_ ?_
    · rw [hp,show clock (p v) = v+R i x from clock_event _ _]
      linarith only [hv.1]
    · rw [hp,show clock (p v) = v+R i x from clock_event _ _, TiltedCutoff.shrinkRoof]
      calc
        v+R i x < θ*d+R i x := add_lt_add_right hv.2 _
        _ = _ := by rw [← hgap]; ring
  have hV : ContDiff ℝ ∞ V := decode_smooth (hDat i).smoothCut (hF i).smooth
  have hBase : p₀ ∈ u.dom := ((hDat i).trace x (by rw [← sub_pos,hgap]; exact hd)).1
  have hPos : 0 < clock p₀ := by
    rw [show clock p₀ = R i x from clock_event _ _]
    exact (hDat i).positiveCut x
  have hEdge := first_germ_at_vertical_edge (R i x) (θ*d) x (mul_pos hθ hd)
    ((u.smooth p₀ hBase).contDiffAt (world_nhds hPos))
    (hV.contDiffAt.of_le (by simp)) (fun v hv => (hreach v hv).2)
  have ht' : t ∈ Ioo 0 (θ*d) := ⟨ht.1,ht.2.trans_lt hθτ⟩
  obtain ⟨hDom,hSame⟩ := hreach t ht'
  have hDr := hDrift i x t ht.1.le (ht'.2.trans hθd)
  dsimp only at hDr ⊢
  refine ⟨hDom,hV.contDiffAt.congr_of_eventuallyEq hSame,?_,?_⟩
  · rw [hSame.self_of_nhds,hEdge.1]
    exact hDr.1
  · intro j
    have hjet := (jet_congr hSame [j]).self_of_nhds
    change step j u.sol (p t) = step j V (p t) at hjet
    rw [hjet,hEdge.2]
    exact hDr.2 j

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_attached_physical_first_drift
