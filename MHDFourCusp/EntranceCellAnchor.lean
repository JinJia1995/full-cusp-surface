import MHDFourCusp.EntranceCellWeak

/-!
# Reference jets at the common physical anchor

The estimate J ≥ c ε⁵¹ controls ε⁵¹/J. Differentiating the
reciprocal costs one further power of J in the denominator, so
ε¹⁰²/J has bounded first derivatives. This extra factor is needed
only on differences of the two physical solutions.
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

def J (z : Space 2) := c.w.J (planeProj z)
def anchor (V : Divergence.Field) (z : Space 2) :=
  weighted (c.J z/c.ε) (jetAt V (c.G z))

theorem lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Σ₀ → X → E} (a : Space 2) (h : Along 𝓕 v (planeProj a) f) :
    Along 𝓕 p a (fun c z => f c (planeProj z)) := by
  refine Along.make h.der ?_ (h.val.congr (Eventually.of_forall fun c => by
    simp only [proj]))
  filter_upwards [h.diff] with c hc
  have he : HasD c.p a planeProj (planeProj a) :=
    ⟨planeProj.differentiableAt,by rw [D,planeProj.fderiv]⟩
  have hh : HasD (planeProj c.p) (planeProj a) (f c) (D (planeProj a) (f c) c.v) := by
    rw [proj]
    exact HasD.eval hc _
  exact hh.comp he

theorem J_lower : floor i * c.ε^51 ≤ c.J c.p := by
  rw [J,proj,pow_succ,← mul_assoc]
  exact (le_div_iff₀ c.pos).mp (floor_bound c.h.time c.hg c.time c.label.le)

theorem J_pos : 0 < c.J c.p := by rw [J,proj]; exact c.J_bounds.1

theorem J_near : ∀ᶠ z in 𝓝 c.p, 0 < c.J z := by
  have h : DifferentiableAt ℝ c.w.J (planeProj c.p) := by rw [proj]; exact c.smooth c.w.smooth_J
  exact (h.comp _ planeProj.differentiableAt).continuousAt.eventually (lt_mem_nhds c.J_pos)

theorem reciprocal : Uniform 𝓕 (fun c : Σ₀ => c.ε^51 / c.J c.p) := by
  refine Uniform.of_le (C := (floor i)⁻¹) (Eventually.of_forall fun c => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (pow_pos c.pos _) c.J_pos),div_le_iff₀ c.J_pos,
    ← div_eq_inv_mul,le_div_iff₀ (floor_pos i),mul_comm]
  exact c.J_lower

theorem along_spacing (a : Space 2) : Along 𝓕 p a (J (i := i) (ρ := ρ) (L := L) (B := B)) :=
  lift a (along_J _)

theorem along_inverse (a : Space 2) :
    Along 𝓕 p a (fun c : Σ₀ => fun z => c.ε^102 * (c.J z)⁻¹) := by
  have hj := along_spacing (i := i) (ρ := ρ) (L := L) (B := B) a
  have hh := reciprocal (i := i) (ρ := ρ) (L := L) (B := B)
  refine Along.make (((Uniform.const 𝓕 (-1:ℝ)).mul (hh.mul hh)).mul hj.der) ?_ ?_
  · filter_upwards [hj.diff] with c hc
    have he := ((hasDerivAt_inv c.J_pos.ne').comp_hasFDerivAt c.p hc.hasFDerivAt).const_smul
      (c.ε^102)
    refine ⟨he.differentiableAt,?_⟩
    change fderiv ℝ (fun z => c.ε^102 • ((fun y : ℝ => y⁻¹) ∘ c.J) z) c.p a = _
    rw [he.fderiv]
    simp only [D,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  apply ((εpow 51).mul hh).congr
  refine Eventually.of_forall fun c => ?_
  dsimp only
  ring

theorem near_proj : ∀ᶠ z in 𝓝 c.p, planeProj z ∈ outgoing (Ioc c.start (c.τ i)) c.R :=
  planeProj.continuous.continuousAt.eventually
    (eventually_mem_set.mpr (by rw [proj]; exact c.inside))

theorem along_N (a : X) : Along 𝓕 v a (fun c : Σ₀ => fun y => c.ε⁻¹ • c.w.N y) := by
  have hu := along_Z (i := i) (ρ := ρ) (L := L) (B := B) a
  have hv := hu.smooth tend_Z
    (normalized_smooth (i := i) rest_oblique (row_ne i rest_oblique.1 (slope_ne i)))
  apply (hv.add ((along_J a).smul (along_scaled_V a))).congr
  refine Eventually.of_forall fun c => ?_
  filter_upwards [c.inside] with y hy
  rw [c.w.N_eq hy,smul_add,smul_comm c.ε⁻¹ (c.w.J y)]
  have h : normalized i (c.w.Z y) (row (denom i c.ε)) =
      c.ε • normalized i (c.w.Z y) (row (slope i)) := normalized_scale _ _ _ _
  rw [h,inv_smul_smul₀ c.pos.ne']

theorem along_anchor (a : Space 2) :
    Along 𝓕 p a (fun c : Σ₀ => c.anchor c.d.sol) := by
  have hu := lift (i := i) (ρ := ρ) (L := L) (B := B) a (along_Z _)
  have hn := lift (i := i) (ρ := ρ) (L := L) (B := B) a (along_N _)
  apply (hu.prod (hn.prod (Along.const (Uniform.const _ (0:PressureRows.Bundle))))).congr
  refine Eventually.of_forall fun c => ?_
  filter_upwards [c.old_jet] with z hz
  dsimp only [anchor,J]
  rw [PressureRows.weighted_div,hz,Window.spatial,Prod.smul_mk,smul_zero]

theorem tend_anchor :
    Tendsto (fun c : Σ₀ => c.anchor c.d.sol c.p) 𝓕 (𝓝 (fixedSelection i).axisJet) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun c => L*c.ε) (fun _ => dist_nonneg) ?_
    (by simpa using (amplitude (i := i) (ρ := ρ) (L := L) (B := B)).const_mul L)
  intro c
  rw [anchor,J,proj,G_point]
  exact Reference.weighted_close c.h.ready c.h.plane c.hg.toAccurate (fixedSelection i)
    c.box c.interior_time.2 c.y

theorem along_reference (a : Space 2) :
    Along 𝓕 p a (fun c : Σ₀ => fun z => planeState c.w (planeProj z)) := by
  apply lift (f := fun c : Σ₀ => planeState c.w) a
  exact (along_Z _).prod (((along_J _).prod (Along.const (Uniform.const _ 0))).prod
    ((along_V _).prod (Along.const (Uniform.const _ 0))))

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
