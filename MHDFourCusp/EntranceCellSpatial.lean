import MHDFourCusp.EntranceCellAnchor

/-!
# Spatial derivatives of the perturbation on the old graph

The Cartesian data give small differences through two spatial
derivatives. Composition with the old graph multiplies a longitudinal
derivative by J. No reciprocal spacing occurs at this step.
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


def perturb : Divergence.Field := c.u.sol - c.d.sol

def scale (m : ℕ) (f : Σ₀ → Divergence.Field) (c : Σ₀) (z : Space 2) :=
  (c.ε^m)⁻¹ • f c (c.G z)

theorem diff : ContDiffAt ℝ ∞ c.perturb (c.G c.p) := by
  rw [G_point]
  exact c.close.smooth.sub c.plane.1

theorem perturb_D (a : Space 2) :
    ∀ᶠ z in 𝓝 (c.G c.p), D a c.perturb z = D a c.u.sol z - D a c.d.sol z := by
  rw [G_point]
  have h₁ : ContDiffAt ℝ 1 c.u.sol c.z := c.close.smooth.of_le (by decide)
  have h₂ : ContDiffAt ℝ 1 c.d.sol c.z := c.plane.1.of_le (by decide)
  filter_upwards [h₁.eventually (by simp),h₂.eventually (by simp)] with z hu hd
  erw [D,perturb,fderiv_sub (hu.differentiableAt le_rfl) (hd.differentiableAt le_rfl)]
  rfl

theorem spatial_small {k : ℕ} (hk : k ≤ 2) (α : Word k) :
    ‖(c.ε^260)⁻¹ • spaceJet α c.perturb (c.G c.p)‖ ≤ 1 := by
  rw [G_point,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos c.pos _)),
    ← div_eq_inv_mul,div_le_iff₀ (pow_pos c.pos 260),one_mul]
  exact (c.close.small k (by have := c.h.order; omega) α).trans
    ((half_le_self (pow_pos c.pos _).le).trans (pow_le_pow_of_le_one c.pos.le c.small c.gain))

theorem pull_D {f : Divergence.Field} {a b : Space 2}
    (h : HasD c.p a c.G b) (hd : DifferentiableAt ℝ f (c.G c.p)) (r : ℝ) :
    HasD c.p a (fun y => r • f (c.G y)) (r • D b f (c.G c.p)) := by
  have he := (HasD.eval hd b).comp h
  exact (scaled_derivative he.diff _ _).change (congrArg (r • ·) he.value)

theorem along_spatial {f : Σ₀ → Divergence.Field} {k : ℕ} (hk : k ≤ 1)
    (α : Word k) (he : ∀ c, f c = spaceJet α c.perturb)
    (hd : ∀ c, DifferentiableAt ℝ (f c) (c.G c.p)) (j : Fin 3) :
    Along 𝓕 p (dx j) (scale 260 f) := by
  have hv : Uniform 𝓕 (fun c => scale 260 f c c.p) := by
    refine Uniform.of_le (C := 1) (Eventually.of_forall fun c => ?_)
    rw [scale,he]
    exact c.spatial_small (by omega) _
  have hh (m : Fin 3) : Uniform 𝓕
      (fun c => (c.ε^260)⁻¹ • D (dx m) (f c) (c.G c.p)) := by
    refine Uniform.of_le (C := 1) (Eventually.of_forall fun c => ?_)
    have hh := c.spatial_small (k := k+[m].length) (by simp; omega) (appendWord α [m])
    rw [← CartesianEnergy.step_spaceJet,← he] at hh
    exact hh
  cases j using Fin.cases with
  | zero =>
    refine Along.make (unif_J.smul (hh 0)) (Eventually.of_forall fun c => ?_) hv
    apply (c.pull_D (c.spatial_D 0) (hd c) (c.ε^260)⁻¹).change
    rw [if_pos rfl,D,map_smul,smul_comm]
    rfl
  | succ j =>
    refine Along.make (hh j.succ) (Eventually.of_forall fun c => ?_) hv
    have h := c.spatial_D j.succ
    rw [if_neg (Fin.succ_ne_zero j)] at h
    exact c.pull_D h (hd c) _

theorem along_value (j : Fin 3) :
    Along 𝓕 p (dx j) (scale 260 (perturb (i := i) (ρ := ρ) (L := L) (B := B))) :=
  along_spatial (k := 0) (by decide) (fun _ => 0)
    (fun c => (CartesianEnergy.spaceJet_zero _ _).symm)
    (fun c => c.diff.differentiableAt (by simp)) j

theorem along_gradient (m j : Fin 3) :
    Along 𝓕 p (dx j) (scale 260 (fun c : Σ₀ => D (dx m) c.perturb)) := by
  let α : Word 0 := fun _ => 0
  refine along_spatial (k := 0+[m].length) (by simp) (appendWord α [m]) ?_
    (fun c => (HasD.mixed (c.diff.of_le (by decide)) db _).diff) j
  intro c
  rw [← CartesianEnergy.step_spaceJet,CartesianEnergy.spaceJet_zero]
  rfl

theorem down {m n : ℕ} {a : Space 2} {f : Σ₀ → Divergence.Field} (hle : n ≤ m)
    (h : Along 𝓕 p a (scale m f)) : Along 𝓕 p a (scale n f) :=
  Along.scale_down (f := fun c => f c ∘ c.G) pos small hle h

theorem unscale {m : ℕ} {a : Space 2} {f : Σ₀ → Divergence.Field}
    (h : Along 𝓕 p a (scale m f)) : Along 𝓕 p a (fun c => f c ∘ c.G) := by
  apply (down (Nat.zero_le _) h).congr
  exact Eventually.of_forall fun c => Eventually.of_forall fun x => by
    simp only [scale,pow_zero,inv_one,one_smul,Function.comp_apply]

theorem plane_value : (fun z => c.d.sol (c.G z)) =ᶠ[𝓝 c.p] fun z => c.w.Z (planeProj z) :=
  c.old_jet.mono fun _ hz => congrArg Prod.fst hz

theorem along_plane (a : Space 2) :
    Along 𝓕 p a (fun c : Σ₀ => c.d.sol ∘ c.G) :=
  (lift a (along_Z _)).congr (Eventually.of_forall fun c => c.plane_value.symm)

theorem tend_plane :
    Tendsto (fun c : Σ₀ => c.d.sol (c.G c.p)) 𝓕 (𝓝 rest) :=
  (tend_Z (i := i) (ρ := ρ) (L := L) (B := B)).congr' (Eventually.of_forall fun c => by
    simpa only [proj] using c.plane_value.eq_of_nhds.symm)

theorem tend_actual :
    Tendsto (fun c : Σ₀ => c.u.sol (c.G c.p)) 𝓕 (𝓝 rest) := by
  have ht := (along_value (i := i) (ρ := ρ) (L := L) (B := B) 0).val.vanish
    (tends_pow (n := 260) (by decide))
  have hu := ht.add tend_plane
  rw [zero_add] at hu
  apply hu.congr'
  refine Eventually.of_forall fun c => ?_
  dsimp only [scale,perturb,Pi.sub_apply]
  rw [smul_inv_smul₀ (pow_pos c.pos _).ne',sub_add_cancel]

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
