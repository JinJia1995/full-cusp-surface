import MHDFourCusp.TiltedNativeAttachFamily
import MHDFourCusp.TiltedPhysicalWindow

/-! Recapture the padded pressure roots in the greatest MHD solution
itself, after the restart has been attached. The time depends on the
common energy, speed and roof margins, not on the cut or on a label. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.FullBoundary FullShear Set Filter
open Divergence (Point)
open scoped ContDiff Topology

theorem uniform_attached_pressure_roots :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧ ∀ {I : Type} {datum : Cauchy.Datum}
      (u : Development (Cauchy.problem Ω datum)) (hu : Greatest u)
      (E d δ γ C : ℝ) (hE : 0 ≤ E) (hd : 0 < d) (hδ : 0 < δ) (hγ : 0 < γ) (hC : 0 ≤ C)
      (ell : State →L[ℝ] ℝ) (R T : I → Space → ℝ) (g : I → Datum),
      (∀ i, AttachDatum datum u (Metric.closedBall rest ρ) E d (R i) (T i) (g i)) →
      ∃ σ > 0, ∀ (i : I) (a s₀ k : ℝ) (y : Space) (l r A B : ℝ),
        l < r → 0 < k → k ≤ C →
        let line := fun x : ℝ => y+x • (Pi.single 0 1 : Space)
        let atCut := fun x => ell (g i (line x))
        (∀ x ∈ Icc l r, R i (line x) = a+s₀*k ∧ T i (line x)-R i (line x) = d) →
        atCut l ≤ A-δ → B+δ ≤ atCut r →
        (∀ x ∈ Icc l r, γ ≤ deriv atCut x) →
        ∀ h ∈ Ioc 0 σ,
        let p := fun x => event (a+(s₀+h)*k) (line x)
        let P := fun x => ell (u.sol (p x))
        (∀ x ∈ Icc l r, p x ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol (p x)) ∧
        (∀ x ∈ Ioo l r, γ/2 ≤ deriv P x) ∧
        ∀ c ∈ Icc A B, ∃! x, x ∈ Ioo l r ∧ P x = c := by
  obtain ⟨ρ,hρ,hTraceBall,attach⟩ := uniform_native_attach_family
  refine ⟨ρ,hρ,hTraceBall,?_⟩
  intro I datum u hu E d δ γ C hE hd hδ hγ hC ell R T g hDat
  obtain ⟨r₀,hr₀,J,hJ,hJd,E',hE',θ,hθ,hθ₁,hθr,hAttach⟩ :=
    attach u hu E d hE hd R T g hDat
  obtain ⟨τ,hτ,_,windows⟩ := uniform_tilted_physical_window hJ hJd
    E' r₀ δ γ C hE' hr₀ hδ hγ hC ell
  let σ := min τ (θ*d/(2*(C+1)))
  have hσ : 0 < σ := lt_min hτ (by positivity)
  refine ⟨σ,hσ,?_⟩
  intro i a s₀ k y l r A B hlr hk hkC
  dsimp only
  intro hBand hL hU hdP h hh
  let line : ℝ → Space := fun x => y+x • (Pi.single 0 1 : Space)
  let p : ℝ → Point := fun x => event (a+(s₀+h)*k) (line x)
  let H : Space → ℝ := TiltedCutoff.shrinkRoof θ (R i) (T i)
  have hhτ : h ∈ Icc 0 τ := ⟨hh.1.le,hh.2.trans (min_le_left _ _)⟩
  have hht : h*k < θ*d := by
    have hb := (le_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp (hh.2.trans (min_le_right _ _))
    have ht := mul_le_mul_of_nonneg_left hkC hh.1.le
    nlinarith only [hb,ht,hh.1,hC]
  obtain ⟨F,hF,hReach⟩ := hAttach i
  let Q : ℝ → ℝ → ℝ := fun t x => ell (extract F (event t (line x)))
  have hTrace : Q 0 = fun x => ell (g i (line x)) := by
    funext x
    change ell (Aug.physical (F (event 0 (line x)))) = _
    rw [hF.trace _ (clock_event _ _),input_event,profile,Aug.physical_pair]
  have hQL : Q 0 l ≤ A-δ := by rw [hTrace]; exact hL
  have hQU : B+δ ≤ Q 0 r := by rw [hTrace]; exact hU
  have hQD : ∀ x ∈ Icc l r, γ ≤ deriv (Q 0) x := by rw [hTrace]; exact hdP
  have win := windows (R i) (g i) F hF a s₀ k y l r A B hlr hk.le hkC
    (fun x hx => (hBand x hx).1) hQL hQU hQD h hhτ
  have hp (x : ℝ) : Cartesian.spaceProj 2 (p x) = line x := by
    have hzero : Cartesian.spaceProj 2 Divergence.dt = 0 := by
      funext j
      simp [Cartesian.spaceProj,Divergence.dt,Cartesian.e]
    simp [p,event,map_add,map_smul,hzero]
  have hReach' (x : ℝ) (hx : x ∈ Icc l r) :
      p x ∈ u.dom ∧ u.sol =ᶠ[𝓝 (p x)] decode (R i) F := by
    have hb := hBand x hx
    change R i (line x) = a+s₀*k ∧ T i (line x)-R i (line x) = d at hb
    have he : clock (p x) = a+(s₀+h)*k := clock_event _ _
    apply hReach (p x)
    · rw [hp,he,hb.1]
      linarith only [mul_pos hh.1 hk]
    · rw [hp,he]
      change a+(s₀+h)*k < H (line x)
      have hg : H (line x)-R i (line x)=θ*d := by
        rw [TiltedCutoff.shrinkRoof_margin,hb.2]
      linarith only [hg,hb.1,hht]
  let P : ℝ → ℝ := fun x => ell (u.sol (p x))
  let V : ℝ → ℝ := fun x => ell (decode (R i) F (p x))
  have hPV (x : ℝ) (hx : x ∈ Icc l r) : P x = V x :=
    congrArg ell (hReach' x hx).2.self_of_nhds
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨hc,he⟩ := hReach' x hx
    exact ⟨hc,(decode_smooth (hDat i).smoothCut hF.smooth).contDiffAt.congr_of_eventuallyEq he⟩
  · intro x hx
    have hPVg : P =ᶠ[𝓝 x] V := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact hPV z (Ioo_subset_Icc_self hz)
    change γ/2 ≤ deriv P x
    rw [hPVg.deriv_eq]
    exact win.1.2.2 x hx
  · intro c hc
    obtain ⟨x,hx,huniq⟩ := win.2 c hc
    exact ⟨x,⟨hx.1,(hPV x (Ioo_subset_Icc_self hx.1)).trans hx.2⟩,
      fun z hz => huniq z ⟨hz.1,(hPV z (Ioo_subset_Icc_self hz.1)).symm.trans hz.2⟩⟩

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_attached_pressure_roots

