import MHDFourCusp.CollarNativeFromGerms
import MHDFourCusp.CollarNativeLift
import MHDFourCusp.CollarNormalizedSlice
import MHDFourCusp.CollarAllJetsMHD

/-! Construct the genuine local MHD solution on a translated exterior
rectangle, with the original entrance trace and ordinary high
Cartesian spatial derivatives. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp FullShear Cartesian LocalConstruction Strip Set Filter Topology MHD CollarScaled Cusp.Chain
open MHD.CartesianEnergy (clock)
open scoped ContDiff Topology
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "p₂" => (2 * Real.pi)
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private theorem centerShift_join (c s : ℝ) (z : Point 2) :
    centerShift c (centerJoin s c z) = nativeJoin s z := by
  unfold centerShift centerJoin
  exact add_sub_cancel_right _ _

private theorem time_centerJoin (c s : ℝ) (z : Point 2) : time 2 (centerJoin s c z) = s := by
  rw [centerJoin_event]
  exact FullAtlas.time_event _ _ _

private theorem spatial_nativeJoin (s : ℝ) (z : Point 2) :
    spaceProj 2 (nativeJoin s z) = z := rfl

private theorem center_coordinates (z : Space 2) (c : ℝ) :
    centerJoin (time 2 z) c (spaceProj 2 (centerShift c z)) = z := by
  funext j
  cases j <;> simp [centerJoin,centerShift,nativeJoin,Cartesian.time,Cartesian.e,Cartesian.spaceProj]

private theorem center_proj_long (z : Space 2) (c : ℝ) :
    (spaceProj 2 (centerShift c z)) 0 = Cartesian.longitudinal 2 z-c := by
  simp [centerShift,Cartesian.spaceProj,Cartesian.longitudinal,Cartesian.e]

private theorem initial_event (s : ℝ) (z : Space 2) :
    PressureEnergy.event s (spaceProj 2 z) = nativeJoin s (spaceProj 2 z) := by
  rw [nativeJoin_spatial]
  rfl

def scaledField (ε : ℝ) (v : Divergence.Field) := fun z => ε⁻¹ • (v z-MHD.rest)

set_option maxHeartbeats 1800000 in
theorem exterior_local_from_germs {K A r η : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hr : 0 < r) (hη : 0 < η) (hΩ : Metric.ball MHD.rest η ⊆ MHD.Ω) (m : ℕ) :
    ∃ a > (0:ℝ), a = η/(2*(K+1)) ∧ ∃ ρ > (0:ℝ), ∃ C ≥ (0:ℝ),
      ∀ (f : Divergence.Field) (ε s c : ℝ), ε ∈ Ioc 0 a →
      let u := normalizedSlice s c ε f
      (∀ z : Point 2, |z 0| ≤ 2*r → ContDiffAt ℝ ∞ u z) →
      (∀ z : Point 2, |z 0| ≤ 2*r → ∀ β : List (Fin 3), β.length ≤ m+6 → ‖mixed ax β u z‖ ≤ A) →
      (∀ z : Point 2, |z 0| ≤ 2*r → u (z+p₂ • ax 1) = u z) →
      (∀ z : Point 2, |z 0| ≤ 2*r → u (z+p₂ • ax 2) = u z) →
      (∀ z : Point 2, |z 0| ≤ 2*r → ‖Aug.physical (u z)‖ ≤ K) →
      ∃ v : Divergence.Field, ContDiff ℝ ∞ v ∧
        (∀ j : Fin 2, Function.Periodic v (p₂ • e (some j.succ))) ∧
        (∀ z : Space 2, time 2 z = s → |Cartesian.longitudinal 2 z-c| < r → v z = f z) ∧
        (∀ z ∈ rectangle s c ρ r, v z ∈ Metric.ball MHD.rest η ∧ Divergence.SolvesAt v z ∧
          ∀ α : PressureWord.Word, α.length ≤ m →
            ‖PressureWord.jet α (scaledField ε v) z‖ ≤ C) := by
  obtain ⟨a,ha,haEq,ρ,hρ,J,hJ,hJG,C,hC,h⟩ :=
    native_from_germs (p := p₂) (q := p₂) hK hA hr hη hΩ m
  obtain ⟨C',hC',hAll⟩ := uniform_normalized_from_pointwise hJ (hJG.trans (preimage_mono hΩ)) C m
  let L := Aug.physical (E := State) (W := ℝ)
  refine ⟨a,ha,haEq,ρ/4,by positivity,‖L‖*C',mul_nonneg (norm_nonneg _) hC',?_⟩
  intro f ε s c hε u hu hj hp hq hb
  obtain ⟨V,hV,hTrace,hSafe,hPDE,hJets⟩ :=
    h u ε ⟨hε.1.le,hε.2⟩ hu hj hp hq (fun z hz => ⟨hb z hz,Aug.passive_pair _ _⟩)
  obtain ⟨F,hF,hPer,hFval,hFeq⟩ := native_center_lift c s ρ hρ V hV hPDE
  let v := decode ∘ F
  have htF (z : Space 2) (hz : time 2 z = s) (hx : |Cartesian.longitudinal 2 z-c| < r) :
      F z = u (spaceProj 2 (centerShift c z)) := by
    rw [hFval z (by rw [hz,sub_self,abs_zero]; positivity),hz,sub_self]
    exact hTrace _ (by rw [center_proj_long]; exact hx.le)
  have haTag (z : Space 2) (hz : clock z = s) (hx : |Cartesian.longitudinal 2 z-c| < r) :
      Aug.passive (F z) = ε := (congrArg (Aug.passive (E := State) (W := ℝ)) (htF z hz hx)).trans
        (Aug.passive_pair _ _)
  have hRange (z : Space 2) (hz : |clock z-s| < ρ/4) : F z ∈ J := by
    change |time 2 z-s| < ρ/4 at hz
    rw [hFval z hz.le]
    apply hSafe
    exact abs_le.mp (hz.le.trans (by linarith only [hρ]))
  have hBall (z : Space 2) (hz : |clock z-s| < ρ/4) : v z ∈ Metric.ball MHD.rest η :=
    hJG (hRange z hz)
  refine ⟨v,decode_smooth.comp hF,?_,?_,?_⟩
  · intro j z
    have h := hPer j z
    fin_cases j <;> simpa [v] using congrArg decode h
  · intro z hz hx
    change decode (F z) = _
    rw [htF z hz hx]
    change decode (Aug.pair (ε⁻¹ • (f (centerJoin s c (spaceProj 2 (centerShift c z))) - MHD.rest)) ε) = _
    rw [← hz,center_coordinates,decode,Aug.passive_pair,Aug.physical_pair,
      smul_smul,mul_inv_cancel₀ hε.1.ne',one_smul,add_sub_cancel]
  · intro z hz
    have hTag := passive_on_rectangle (show 0 < ρ/4 by positivity) hF hFeq haTag hz
    refine ⟨hBall z hz.1,decode_solves (hF.differentiable (by simp) z) (hΩ (hBall z hz.1))
       hTag (hFeq z hz.1),?_⟩
    let t := time 2 z
    let x := spaceProj 2 (centerShift c z)
    have htz : |t-s| < ρ/4 := hz.1
    have hj (y : Point 2) : F (centerJoin t c y) = V (t-s,cover3 y) := by
      rw [hFval _ (by rw [time_centerJoin]; exact htz.le),time_centerJoin,
        centerShift_join,spatial_nativeJoin]
    have hts : t-s ∈ Ioo (-ρ) ρ := by
      obtain ⟨h₁,h₂⟩ := abs_lt.mp htz
      exact ⟨by linarith only [hρ,h₁],by linarith only [hρ,h₂]⟩
    have hspace (β : List (Fin 3)) (hβ : β.length ≤ m) :
        ‖mixed e (β.map some) F z‖ ≤ C := by
      have he := centerJoin_mixed t c x β hF.contDiffAt
      rw [show F ∘ centerJoin t c = fun y => V (t-s,cover3 y) from funext hj,
        center_coordinates] at he
      rw [← he]
      have hj := hJets (t-s) hts β hβ (cover3 x)
      rw [cylinderJet_cover3] at hj
      exact hj
    have heq : ∀ᶠ y in 𝓝 z, equation CollarScaled.longitudinal CollarScaled.transverse F y := by
      filter_upwards [(isOpen_lt ((time 2).continuous.sub continuous_const).abs continuous_const).mem_nhds htz] with y hy
      exact hFeq y hy
    intro α hα
    have htime := hAll F z (hRange z hz.1) hF.contDiffAt heq hspace α hα
    have hg : scaledField ε v =ᶠ[𝓝 z] Aug.physical ∘ F :=
      normalized_decode_germ hε.1.ne' hTag
    rw [(PressureWord.jet_congr hg α).self_of_nhds]
    change ‖PressureWord.jet α (fun z => L (F z)) z‖ ≤ _
    rw [PressureWord.jet_linear hF.contDiffAt L]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left htime (norm_nonneg _))

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.exterior_local_from_germs
