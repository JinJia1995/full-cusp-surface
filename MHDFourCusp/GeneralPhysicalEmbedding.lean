import MHDFourCusp.GeneralPhysicalWords

/-!
# Realization of smooth solenoidal data with exactly the prescribed support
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

theorem representative_eq (hN : 2 ≤ N) (Z : H N) {f : Space → State}
    (hf : Continuous f) (he : lift (embed N Z) =ᵐ[volume] f) :
    representative (embed N Z) = f :=
  Measure.eq_of_ae_eq ((representative_ae _).trans he)
    (Weak.continuous (J := words Z.val) (α := []) Z.property.1 hN) hf

theorem representative_smul (hN : 2 ≤ N) (Z : H N) (a : ℝ) :
    representative (embed N (a • Z)) = a • representative (embed N Z) := by
  have hc : Continuous (representative (embed N Z)) :=
    Weak.continuous (J := words Z.val) (α := []) Z.property.1 hN
  refine representative_eq hN (a • Z) (f := a • representative (embed N Z))
    (by
      change Continuous (fun z => a • representative (embed N Z) z)
      exact continuous_const.smul hc) ?_
  rw [map_smul]
  filter_upwards [lift_smul_ae a (embed N Z),representative_ae (embed N Z)] with z hl hr
  rw [hl,Pi.smul_apply,Pi.smul_apply,hr]

/-- All smooth tests of bounded longitudinal support with the two physical
periods and zero magnetic divergence have a unique compatible class.
The last identity records the whole derivative array used in its norm. -/
theorem supported_test (hN : 2 ≤ N) {f : Space → State}
    (hf : ContDiff ℝ ∞ f) (hp : GraphStep.Periods f)
    (hz : ∀ z : Space, D < |z 0| → f z = 0)
    (hd : ∀ z, Divergence.datumDiv f z = 0) :
    ∃! Z : H N, Z ∈ supported N D ∧ representative (embed N Z) = f ∧
      ∀ α : List (Fin 3), α.length ≤ N → lift (words Z.val α) =ᵐ[volume] cylinderJet α f := by
  obtain ⟨J,hm⟩ := test_words hf hp hz
  have hw := test_weak hf hm N
  have hs := test_solenoidal hd hm
  have hn : 1 ≤ N := by omega
  let Z := pack hn hw hs
  have eq : embed N Z = J [] := pack_embed hn hw hs
  have rep : representative (embed N Z) = f :=
    representative_eq hN Z hf.continuous (by rw [eq]; exact hm [])
  refine ⟨Z,⟨(supported_iff hN Z).mpr (by rw [rep]; exact hz),rep,?_⟩,?_⟩
  · intro α hα
    change lift (words (collect N J) α) =ᵐ[volume] _
    rw [words_collect J hα]
    exact hm α
  · intro W hW
    apply embed_injective N
    apply lift_unique
    exact (representative_ae _).symm.trans
      ((EventuallyEq.of_eq (hW.2.1.trans rep.symm)).trans (representative_ae _))

theorem small_ray (Z : H N) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, a • Z ∈ Metric.ball (0 : H N) δ := by
  have h : Continuous (fun a : ℝ => a • Z) := continuous_id.smul continuous_const
  exact (h.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
    (Metric.isOpen_ball.eventually_mem (by simpa using hδ))

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.representative_eq
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.representative_smul
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.supported_test
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.small_ray
