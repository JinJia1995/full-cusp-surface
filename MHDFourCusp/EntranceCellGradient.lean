import MHDFourCusp.EntranceCellChange

/-!
# Uniform first derivatives in the perturbed pressure coordinates

The change of labels has the form H(z) = z + correction(z) db. Its
first derivatives differ from the identity by O(ε¹⁰⁶). First invert
the longitudinal equation. Substitution then bounds every derivative
in the new coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db dy HasD)
open MHD.CartesianEnergy (perturbedProblem)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
open MHD.PressureRows (D)
namespace Sample
variable (c : Sample i ρ L B)

local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => incoming i ρ L B
local notation "X" => PlaneEquations.Point
open MHD.Divergence (dx dt)
open MHD.CartesianEnergy (Word spaceJet appendWord)

open MHD.PressureWord (Q state)

theorem correction_bound (k : PressureWord.Index) :
    Along 𝓕 p (e k) (fun c : Σ₀ => fun z => (c.ε^106)⁻¹ * c.correction z) := by
  apply ((along_u k).linear (row (slope i))).congr
  refine Eventually.of_forall fun c => Eventually.of_forall fun z => ?_
  dsimp only [scale,correction,denom]
  rw [map_smul,smul_eq_mul]
  change (c.ε^107)⁻¹ * ((slope i)⁻¹ * _) =
    (c.ε^106)⁻¹ * ((c.ε*slope i)⁻¹ * _)
  rw [mul_inv,← inv_pow,← inv_pow]
  ring

theorem correction_diff : DifferentiableAt ℝ c.correction c.p :=
  (row (denom i c.ε)).differentiableAt.comp c.p
    ((c.diff.differentiableAt (by simp)).comp c.p c.time_D.diff)

theorem small_correction (k : PressureWord.Index) :
    Uniform 𝓕 (fun c : Σ₀ => (c.ε^106)⁻¹ * D (e k) c.correction c.p) := by
  apply (correction_bound k).der.congr
  exact Eventually.of_forall fun c => (scaled_derivative c.correction_diff (c.ε^106)⁻¹ _).value

theorem tend_correction (k : PressureWord.Index) :
    Tendsto (fun c : Σ₀ => D (e k) c.correction c.p) 𝓕 (𝓝 0) := by
  apply ((small_correction k).vanish (tends_pow (n := 106) (by decide))).congr'
  exact Eventually.of_forall fun c => smul_inv_smul₀ (pow_pos c.pos _).ne' _

theorem H_D (a : Space 2) : HasD c.p a c.H (a + D a c.correction c.p • db) := by
  have hi : HasD c.p a id a := ⟨differentiableAt_id,by rw [D,fderiv_id]; rfl⟩
  exact (hi.add ((HasD.eval c.correction_diff a).smul (HasD.const _ _ db))).change
    (by rw [smul_zero,add_zero])

theorem transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space 2 → E} (h : DifferentiableAt ℝ f c.target) (a : Space 2) :
    D a (f ∘ c.H) c.p = D a f c.target + D a c.correction c.p • D db f c.target := by
  rw [← c.H_center] at h ⊢
  have he := (HasD.eval h _).comp (c.H_D a)
  exact he.value.trans (by rw [D,map_add,map_smul]; rfl)

theorem unchange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Σ₀ → Space 2 → E} (hd : ∀ c, DifferentiableAt ℝ (f c) c.target)
    (h : ∀ k : PressureWord.Index, Uniform 𝓕 (fun c => D (e k) (f c ∘ c.H) c.p))
    (k : PressureWord.Index) : Uniform 𝓕 (fun c => D (e k) (f c) c.target) := by
  have hh : Tendsto (fun c : Σ₀ => 1 + D db c.correction c.p) 𝓕 (𝓝 1) := by
    simpa only [add_zero] using (tend_correction (i := i) (ρ := ρ) (L := L)
      (B := B) (some 0)).const_add 1
  have hb : Uniform 𝓕 (fun c => D db (f c) c.target) := by
    apply ((Uniform.tendsto (hh.inv₀ one_ne_zero)).smul (h (some 0))).congr
    filter_upwards [hh.eventually (eventually_ne_nhds one_ne_zero)] with c hc
    change (1 + D db c.correction c.p)⁻¹ • D db (f c ∘ c.H) c.p = _
    rw [c.transfer (hd c),inv_smul_eq_iff₀ hc,add_smul,one_smul]
  apply ((h k).sub ((Uniform.tendsto (tend_correction k)).smul hb)).congr
  refine Eventually.of_forall fun c => ?_
  dsimp only
  rw [c.transfer (hd c),add_sub_cancel_right]

theorem gradient_bound (k : PressureWord.Index) :
    Uniform 𝓕 (fun c : Σ₀ => PressureWord.gradient (state c.f) c.target k) :=
  unchange (f := fun c : Σ₀ => state c.f) (fun c => c.point.packed.differentiableAt (by simp))
    (fun j => (along_current j).der) k

theorem gradients :
    ∃ A > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ c : Σ₀, c.ε = ε →
      ∀ j, ‖PressureWord.gradient (state c.f) c.target j‖ ≤ A := by
  have hv : Uniform 𝓕 (fun c : Σ₀ => PressureWord.gradient (state c.f) c.target) :=
    Uniform.pi gradient_bound
  obtain ⟨A,hA,s,hs,hv⟩ := hv
  refine ⟨A,hA,?_⟩
  filter_upwards [hs] with ε hε c hc j
  exact (norm_le_pi_norm _ j).trans (hv (show c.ε ∈ s by rw [hc]; exact hε))

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
