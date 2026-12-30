import MHDFourCusp.TiltedRestart27Iterated
import MHDFourCusp.TiltedMovingWaveRange

/-!
# The angular gradient in the physical residue

The limiting angular derivative is that of the same measured
contact time. The additive entrance offset may be of order the
inverse amplitude, and disappears from all derivative estimates.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureWord.Top.Joint.Fiber (angularGradient)
open scoped ContDiff

theorem offset_derivative (g : ℕ → Angles → ℝ) {f : Angles → ℝ} {a C : ℝ}
    (sm : ∀ j, ContDiff ℝ 11 (g j))
    (cost : ∀ j z n, n ≤ 2 → ‖iteratedFDeriv ℝ n (fun y => g j y-a) z‖ ≤ C)
    (lim : ∀ z, Tendsto (fun j => g j z) along (𝓝 (f z))) :
    ∀ z, Tendsto (fun j => fderiv ℝ (g j) z) along (𝓝 (fderiv ℝ f z)) ∧
      ‖fderiv ℝ f z‖ ≤ C := by
  let p := fun j y => g j y-a
  let D := fun j => fderiv ℝ (p j)
  have eq : value p = fun y => f y-a := funext fun y => ((lim y).sub_const a).limUnder_eq
  have fee (j z) : ‖p j z‖ ≤ C ∧ ‖D j z‖ ≤ C := by
    have lo := cost j z 0 (by decide)
    have hi := cost j z (0+1) (by decide)
    rw [norm_iteratedFDeriv_zero] at lo
    rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at hi
    exact ⟨lo,hi⟩
  have paid (j z) : ‖iteratedFDeriv ℝ 1 (D j) z‖ ≤ C := by
    rw [show D j = fderiv ℝ (p j) from rfl,norm_iteratedFDeriv_fderiv]
    exact cost j z 2 le_rfl
  have hc := (norm_nonneg _).trans (fee 0 0).1
  have h (j) : ContDiff ℝ 11 (p j) := (sm j).sub contDiff_const
  obtain ⟨_,all⟩ := first p D hc convex_univ
    (Eventually.of_forall fun j z _ => ((h j).differentiable (by decide) z).hasFDerivAt.hasFDerivWithinAt)
    (Eventually.of_forall fun j z _ => fee j z)
    (Eventually.of_forall fun j x _ y _ =>
      jet_lipschitz ((h j).fderiv_right (by decide)) (paid j) x y)
  intro z
  obtain ⟨der,_,limit⟩ := all z (mem_univ z)
  have identity := (der.hasFDerivAt univ_mem).fderiv
  rw [eq,fderiv_sub_const] at identity
  rw [identity]
  exact ⟨limit.congr' (Eventually.of_forall fun j => by
    unfold D p
    rw [fderiv_sub_const]),
    le_of_tendsto limit.norm (Eventually.of_forall fun j => (fee j z).2)⟩

theorem time_derivative {S : ℕ → Angles → ℝ} {T : Angles → ℝ} {t₀ τ ε : ℝ}
    (he : ε ∈ Ioc 0 1) (sm : ∀ j, ContDiff ℝ 11 (fun z => t₀+S j z))
    (cost : ∀ j z n, n ≤ 11 → ‖iteratedFDeriv ℝ n (fun y => t₀+S j y-τ) z‖ ≤ ε^16)
    (lim : ∀ z, Tendsto (fun j => t₀+S j z) along (𝓝 (T z))) :
    ∀ z, Tendsto (fun j => fderiv ℝ (S j) z) along (𝓝 (fderiv ℝ T z)) ∧
      Tendsto (fun j => angularGradient (S j) z) along (𝓝 (angularGradient T z)) ∧
      ‖angularGradient T z‖ ≤ ε := by
  intro z
  obtain ⟨d,fee⟩ := offset_derivative (fun j y => t₀+S j y) (a := τ)
    sm (fun j y n hn => cost j y n (by omega)) lim z
  have dt : Tendsto (fun j => fderiv ℝ (S j) z) along (𝓝 (fderiv ℝ T z)) :=
    d.congr' (Eventually.of_forall fun j => by rw [fderiv_const_add])
  refine ⟨dt,tendsto_pi_nhds.mpr (fun a => dt.eval_const (Pi.single a 1)),?_⟩
  apply (pi_norm_le_iff_of_nonneg he.1.le).mpr
  intro j
  have one : ‖(Pi.single j 1 : Angles)‖ = 1 :=
    (Pi.norm_single (G := fun _ : Fin 2 => ℝ) (i := j) 1).trans norm_one
  have small : ε^16 ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one he.1.le he.2 (show 1 ≤ 16 by decide)
  exact ((fderiv ℝ T z).le_opNorm (Pi.single j 1)).trans (by rw [one,mul_one]; exact fee.trans small)

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.time_derivative
