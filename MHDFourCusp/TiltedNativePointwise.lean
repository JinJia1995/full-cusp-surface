import MHDFourCusp.TiltedVectorRestart
import FriedrichsCylinderEmbedding
import FriedrichsNativeInput

/-! The restart must retain a uniform bound on spatial jets of the
flattened solution. Individual continuity at the input graph would
not give a common pressure-bracket radius. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.Chain Cusp.LocalConstruction FullShear Set MeasureTheory
open scoped ContDiff

private def rp (_ : Fin 2) : ℝ := 2*Real.pi
private theorem rp_pos (i : Fin 2) : 0 < rp i := mul_pos (by norm_num) Real.pi_pos
private abbrev daxis (i : Fin 3) : Space := Pi.single i 1

private theorem clock_join (s : ℝ) (x : Space) : nativeJoin s x = event s x :=
  nativeJoin_spatial s x

/-- The constant is independent of the graph, datum, cut, and restart
radius. The jets are taken in the coordinates of the graph clock. -/
theorem uniform_step_spatial_three :
    ∃ C ≥ (0:ℝ), ∀ (J : Set Aux) (r B : ℝ) (R : Space → ℝ) (g : Datum) (F : Extended),
      0 ≤ B → Step J r B R g F →
      ∀ s ∈ Icc (-r) r, ∀ (x : Space) (α : List (Fin 3)), α.length ≤ 3 →
        ‖mixed daxis α (fun y => F (event s y) - Aug.pair rest 0) x‖ ≤
          C * Real.sqrt B := by
  letI : Fact (0 < rp 0) := ⟨rp_pos 0⟩
  letI : Fact (0 < rp 1) := ⟨rp_pos 1⟩
  letI : MeasurableSpace Aux := borel Aux
  letI : BorelSpace Aux := ⟨rfl⟩
  obtain ⟨C,hC,embed⟩ := cylinder_low_from_six (E := Aux) (p := rp 0) (q := rp 1)
  refine ⟨C,hC,?_⟩
  intro K r B R g F hB a s hs x α hα
  have hst := a.bounded s (by simpa only [zero_sub,zero_add] using hs)
  let f : ℝ → Aux := fun _ => Aug.pair rest 0
  obtain ⟨u,he,hu,_,hLp,_⟩ := native_input_of_slice_bound
    zero_lt_one rp rp_pos f contDiff_const F a.smooth a.per K s B hB hst
  have he' : u ∘ cover3 = fun y => F (nativeJoin s y) - base (nativeJoin s y) := he
  obtain ⟨hI,hEq⟩ := native_density_integral_from_slice
    zero_lt_one rp rp_pos F base a.smooth contDiff_const s u he'
  have hInt : Integrable (trueSixDensity u) := hI.mp hst.2.1
  have hEnergy : (∫ y, trueSixDensity u y) ≤ B := hEq.symm.trans_le hst.2.2
  have hj (β : List (Fin 3)) (hb : β.length ≤ 6) :
      (∫ y, ‖cylinderJet daxis β u y‖^2) ≤ B := by
    have hi := (hLp β hb).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    refine (integral_mono hi hInt (fun y => ?_)).trans hEnergy
    unfold trueSixDensity
    exact Finset.single_le_sum (fun γ _ => sq_nonneg ‖cylinderJet daxis γ u y‖)
      (Cusp.StripNorm.mem_words.mpr hb)
  have hout := embed (u ∘ cover3) hu (fun β => cylinderJet daxis β u) B hB hLp
    (fun β _ y => (cylinderJet_cover3 daxis β u y).symm) hj x α hα
  rw [he] at hout
  simpa only [clock_join] using hout

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_step_spatial_three
