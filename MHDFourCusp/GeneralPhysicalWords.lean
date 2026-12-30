import MHDFourCusp.GeneralPhysicalDescent
import MHDFourCusp.TiltedRestart27Mean
import FriedrichsSmoothJetCommute

/-!
# All spatial words of a periodic test datum define compatible weak derivatives
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open scoped ContDiff InnerProductSpace
variable {N : ℕ} {D : ℝ}
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1150

variable {f : Space → State}

theorem words_vanish (hz : ∀ z : Space, D < |z 0| → f z = 0) (α : List (Fin 3)) :
    ∀ z : Space, D < |z 0| → cylinderJet α f z = 0 := by
  induction α using List.reverseRecOn with
  | nil => exact hz
  | append_singleton α j ih =>
    intro z hs
    have he : cylinderJet α f =ᶠ[𝓝 z] (fun _ => 0) := by
      have hn : ∀ᶠ y : Space in 𝓝 z, D < |y 0| :=
        ((continuous_apply (0 : Fin 3)).abs.continuousAt).eventually (lt_mem_nhds hs)
      filter_upwards [hn] with y hy using ih y hy
    rw [cylinderJet,Embedding.mixed_append]
    change fderiv ℝ (cylinderJet α f) z (spatialAxis j) = 0
    rw [he.fderiv_eq,fderiv_const]
    rfl

theorem test_words (hf : ContDiff ℝ ∞ f) (hp : GraphStep.Periods f)
    (hz : ∀ z : Space, D < |z 0| → f z = 0) :
    ∃ J : Jets, ∀ α, lift (J α) =ᵐ[volume] cylinderJet α f := by
  have m (α : List (Fin 3)) : ∃ v : Mode, lift v =ᵐ[volume] cylinderJet α f :=
    continuous_mode (Embedding.mixed_smooth spatialAxis α hf).continuous
      (fun j => CartesianEnergy.Solenoidal.mixed_periodic α (hp j)) (words_vanish hz α)
  exact Classical.axiomOfChoice m

theorem test_weak {J : Jets} (hf : ContDiff ℝ ∞ f)
    (hm : ∀ α, lift (J α) =ᵐ[volume] cylinderJet α f) (N : ℕ) : Weak N J := by
  intro α _ j ψ hψ hK
  have hi := LocalConstruction.smooth_weakPartial _ (Embedding.mixed_smooth spatialAxis α hf)
    (spatialAxis j) ψ hψ hK
  have next : lift (J (α++[j])) =ᵐ[volume]
      fun z => fderiv ℝ (cylinderJet α f) z (spatialAxis j) := by
    have h := hm (α++[j])
    rw [cylinderJet,Embedding.mixed_append] at h
    exact h
  refine Eq.trans ?_ hi
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    filter_upwards [next] with z hz using congrArg (ψ z • ·) hz
  · apply integral_congr_ae
    filter_upwards [hm α] with z hz using congrArg ((fderiv ℝ ψ z (spatialAxis j)) • ·) hz

theorem test_solenoidal {J : Jets} (hd : ∀ z, Divergence.datumDiv f z = 0)
    (hm : ∀ α, lift (J α) =ᵐ[volume] cylinderJet α f) : Solenoidal J := by
  have hn : ∀ᵐ z : Space, ∀ j : Fin 3, lift (J [j]) z = cylinderJet [j] f z :=
    ae_all_iff.mpr fun j => hm [j]
  filter_upwards [hn] with z h
  simp_rw [h]
  exact hd z

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.words_vanish
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.test_words
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.test_weak
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.test_solenoidal
