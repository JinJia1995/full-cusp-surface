import MHDFourCusp.EntranceCellSpatial

/-!
# Time derivatives of the perturbation from the MHD equations

Apply the Cartesian equations before changing pressure labels. The
difference of the symbols multiplies a large physical derivative
of the reference. Its first derivative on the old graph becomes
bounded after multiplication by ε¹⁰². The other term contains the
difference of physical derivatives directly.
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


theorem along_actual (j : Fin 3) :
    Along 𝓕 p (dx j) (fun c : Σ₀ => c.u.sol ∘ c.G) := by
  apply ((unscale (along_value j)).add (along_plane _)).congr
  exact Eventually.of_forall fun c => Eventually.of_forall fun z => sub_add_cancel _ _

theorem along_old_column (a : Space 2) (j : Fin 3) :
    Along 𝓕 p a (fun c : Σ₀ => fun z => c.ε^102 • D (dx j) c.d.sol (c.G z)) := by
  cases j using Fin.cases with
  | zero =>
    have hn := lift (i := i) (ρ := ρ) (L := L) (B := B) a (along_N _)
    apply ((along_inverse a).smul ((Along.const (Uniform.tendsto amplitude)).smul hn)).congr
    refine Eventually.of_forall fun c => ?_
    filter_upwards [c.old_jet,c.J_near] with z hz hj
    have he : c.J z • D (dx 0) c.d.sol (c.G z) = c.w.N (planeProj z) :=
      congrArg (fun q : PressureRows.SpatialJet => q.2.1) hz
    rw [smul_inv_smul₀ c.pos.ne',← he,mul_smul,inv_smul_smul₀ hj.ne']
  | succ j =>
    apply (Along.const (Uniform.const 𝓕 (0:State))).congr
    refine Eventually.of_forall fun c => ?_
    filter_upwards [c.old_jet,c.J_near] with z hz hj
    have he : c.J z • D (dx j.succ) c.d.sol (c.G z) = 0 :=
      congrArg (fun q : PressureRows.SpatialJet => q.2.2 j) hz
    have hv := (smul_eq_zero.mp he).resolve_left hj.ne'
    simp only [hv,smul_zero]

def term (j : Fin 3) (z : Space 2) :=
  symbol j (c.u.sol z) (D (dx j) c.u.sol z) -
  symbol j (c.d.sol z) (D (dx j) c.d.sol z)

theorem split_action (he : 0 < c.ε) (U V : State →L[ℝ] State) (u v : State) :
    ((c.ε^260)⁻¹ • (U-V)) (c.ε^102 • v) + U ((c.ε^158)⁻¹ • (u-v)) =
    (c.ε^158)⁻¹ • (U u - V v) := by
  rw [map_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_smul,
    show c.ε^102 * (c.ε^260)⁻¹ = (c.ε^158)⁻¹ by field_simp; ring, map_smul,map_sub,← smul_add]
  congr 1
  abel

theorem along_term (j k : Fin 3) :
    Along 𝓕 p (dx k) (scale 158 (fun c : Σ₀ => c.term j)) := by
  have h := along_actual (i := i) (ρ := ρ) (L := L) (B := B) k
  have ht := h.smooth tend_actual (symbol_smooth j rest_oblique.1)
  have hh := Along.map_difference (f := fun c : Σ₀ => c.u.sol ∘ c.G)
    (g := fun c => c.d.sol ∘ c.G) (r := fun c => (c.ε^260)⁻¹)
    (along_value k) h.diff (along_plane _) tend_actual tend_plane (symbol_smooth j rest_oblique.1)
  have hk := down (n := 158) (by decide) (along_gradient (i := i) (ρ := ρ) (L := L)
    (B := B) j k)
  apply ((hh.apply (along_old_column _ j)).add (ht.apply hk)).congr
  refine Eventually.of_forall fun c => ?_
  filter_upwards [c.time_D.diff.continuousAt.tendsto.eventually (c.perturb_D (dx j))]
    with z hz
  dsimp only [scale,Function.comp_apply,term]
  rw [hz]
  exact c.split_action c.pos _ _ _ _

theorem equations :
    ∀ᶠ z in 𝓝 (c.G c.p), D dt c.perturb z = -(c.term 0 z + c.term 1 z + c.term 2 z) := by
  have hd := c.perturb_D dt
  rw [G_point] at hd ⊢
  filter_upwards [hd,c.close.equation,c.plane.2] with z hd hu hv
  have ha := eq_neg_of_add_eq_zero_left hu.2
  have hb := eq_neg_of_add_eq_zero_left hv.2
  rw [hd,D,D,ha,hb,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Divergence.spatial,term,D]
  abel

theorem along_source (k : Fin 3) :
    Along 𝓕 p (dx k) (scale 158 (fun c : Σ₀ => D dt c.perturb)) := by
  have h (j : Fin 3) := along_term (i := i) (ρ := ρ) (L := L) (B := B) j k
  apply ((Along.const (Uniform.const 𝓕 (0:State))).sub (((h 0).add (h 1)).add (h 2))).congr
  refine Eventually.of_forall fun c => ?_
  filter_upwards [c.time_D.diff.continuousAt.tendsto.eventually c.equations] with z hz
  simp only [scale,hz,smul_neg,smul_add,zero_sub]

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
