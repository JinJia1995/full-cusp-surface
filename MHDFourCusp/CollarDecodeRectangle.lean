import MHDFourCusp.CollarScaledSystem

/-! On the unchanged part of the cutoff data, the auxiliary scalar is
exactly the designated amplitude, so the local normalized solve
decodes to the actual MHD equations there. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CollarScaled
open Cusp FullShear Cartesian Set Filter Topology
open CartesianEnergy (clock)
open scoped ContDiff

def rectangle (s c ρ r : ℝ) : Set (Space 2) :=
  {z | |clock z-s| < ρ ∧ |Cartesian.longitudinal 2 z-c| < r}

theorem rectangle_open (s c ρ r : ℝ) : IsOpen (rectangle s c ρ r) :=
  (isOpen_lt (clock.continuous.sub continuous_const).abs continuous_const).inter
    (isOpen_lt ((Cartesian.longitudinal 2).continuous.sub continuous_const).abs continuous_const)

theorem passive_on_rectangle {F : Space 2 → Aux} {s c ρ r a : ℝ} (hρ : 0 < ρ)
    (hF : ContDiff ℝ ∞ F)
    (he : ∀ z, |clock z-s| < ρ → equation longitudinal transverse F z)
    (htrace : ∀ z, clock z = s → |Cartesian.longitudinal 2 z-c| < r → Aug.passive (F z) = a)
    {z : Space 2} (hz : z ∈ rectangle s c ρ r) :
    Aug.passive ∘ F =ᶠ[𝓝 z] fun _ => a := by
  filter_upwards [(rectangle_open s c ρ r).mem_nhds hz] with w hw
  change Aug.passive (F w) = a
  rw [passive_stationary hρ hF he w hw.1]
  apply htrace
  · exact CartesianEnergy.clock_event _ _
  · have h : Cartesian.longitudinal 2 (PressureEnergy.event s (spaceProj 2 w)) = Cartesian.longitudinal 2 w := by
      simp [Cartesian.longitudinal,PressureEnergy.event,PressureEnergy.vec,Cartesian.e,spaceProj]
    rw [h]
    exact hw.2

theorem rectangle_solves {F : Space 2 → Aux} {s c ρ r a : ℝ} (hρ : 0 < ρ)
    (hF : ContDiff ℝ ∞ F)
    (he : ∀ z, |clock z-s| < ρ → equation longitudinal transverse F z)
    (hsafe : ∀ z, |clock z-s| < ρ → F z ∈ domain)
    (htrace : ∀ z, clock z = s → |Cartesian.longitudinal 2 z-c| < r → Aug.passive (F z) = a)
    {z : Space 2} (hz : z ∈ rectangle s c ρ r) :
    Divergence.SolvesAt (decode ∘ F) z :=
  decode_solves (hF.differentiable (by simp) z) (hsafe z hz.1)
    (passive_on_rectangle hρ hF he htrace hz) (he z hz.1)

theorem normalized_decode_germ {F : Space 2 → Aux} {z : Space 2} {a : ℝ} (ha : a ≠ 0)
    (h : Aug.passive ∘ F =ᶠ[𝓝 z] fun _ => a) :
    (fun z => a⁻¹ • ((decode ∘ F) z - MHD.rest)) =ᶠ[𝓝 z] Aug.physical ∘ F := by
  filter_upwards [h] with w hw
  change Aug.passive (F w) = a at hw
  simp only [Function.comp_apply,decode,hw,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ha,one_smul]

end MHDFourCusp.MHD.CollarScaled

#print axioms MHDFourCusp.MHD.CollarScaled.rectangle_solves
#print axioms MHDFourCusp.MHD.CollarScaled.normalized_decode_germ
