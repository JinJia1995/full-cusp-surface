import MHDFourCusp.EntranceCellCoefficients

/-!
# Transverse derivatives and compression constants

The plane spacing has no transverse derivative. Keep the factor
ε¹⁰⁶ from the weighted comparison when changing pressure labels.
This gives a uniform bound on |Jᵧ| / √J in the low order energy.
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

open MHD.PressureWord (state)
open MHD.PressureEnergy (partialD)
open MHD.PressureEnergy.Solution (graph)

theorem spacing_lower : floor i / 2 * c.ε^51 ≤ c.f.J c.target := by
  have hg := (spacing_germ (u := c.u) c.t c.hs c.hl c.y).eq_of_nhds
  change floor i / 2 * c.ε^51 ≤ (chart c.u c.w ρ).J (event c.s c.l c.y)
  rw [hg,div_mul_eq_mul_div]
  have hh := c.J_lower
  rw [J,proj] at hh
  exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)).trans
    (c.g.at_level c.hs c.hl c.y).2.2.2.1.le

theorem sqrt_inverse :
    Uniform 𝓕 (fun c : Σ₀ => c.ε^106 / Real.sqrt (c.f.J c.target)) := by
  have hp := half_pos (floor_pos i)
  refine Uniform.of_le (C := Real.sqrt (1/(floor i/2))) (Eventually.of_forall fun c => ?_)
  have hj : 0 < c.f.J c.target := c.point.valid.positive
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (pow_pos c.pos _) (Real.sqrt_pos.mpr hj)),
    ← sq_le_sq₀ (div_pos (pow_pos c.pos _) (Real.sqrt_pos.mpr hj)).le (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt hj.le,Real.sq_sqrt (div_pos one_pos hp).le,
    div_le_div_iff₀ hj hp,one_mul,← pow_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one c.pos.le c.small (by decide))
    hp.le).trans c.spacing_lower

theorem pulled_J :
    Along 𝓕 p (e (some 0)) (fun c : Σ₀ => c.f.J ∘ c.H) :=
  (along_current _).snd.fst.fst

theorem compare_J (k : PressureWord.Index) :
    Along 𝓕 p (e k) (fun c : Σ₀ => fun z => (c.ε^106)⁻¹ *
      (c.f.J (c.H z) - c.J z)) := by
  apply ((along_spacing _).mul (along_change k).snd.fst.fst).congr
  refine Eventually.of_forall fun c => ?_
  filter_upwards [c.J_near] with z hj
  change c.J z * ((c.ε^106)⁻¹ *
    ((c.J z)⁻¹ * c.f.J (c.H z) - (c.J z)⁻¹ * c.J z)) = _
  rw [← mul_sub,mul_left_comm,mul_inv_cancel_left₀ hj.ne']

theorem flat_J (j : Fin 2) : HasD c.p (dy j) c.J 0 := by
  have hd : DifferentiableAt ℝ c.w.J (planeProj c.p) := by
    rw [proj]
    exact c.smooth c.w.smooth_J
  have hv : HasD c.p (dy j) planeProj 0 :=
    ⟨planeProj.differentiableAt,by rw [D,planeProj.fderiv]; exact planeProj_trans j⟩
  exact ((HasD.eval hd 0).comp hv).change (by rw [D,map_zero])

theorem J_side (j : Fin 2) :
    Uniform 𝓕 (fun c : Σ₀ => (c.ε^106)⁻¹ * D (dy j) c.f.J c.target) := by
  have hy := (compare_J (i := i) (ρ := ρ) (L := L) (B := B) (some j.succ)).der
  have hb : Uniform 𝓕 (fun c : Σ₀ => D db c.f.J c.target) :=
    (along_packed (some 0)).snd.fst.fst.der
  apply (hy.sub ((small_correction (some j.succ)).mul hb)).congr
  refine Eventually.of_forall fun c => ?_
  have hd : DifferentiableAt ℝ c.f.J c.target := (c.point.valid.J_D db).diff
  have he : HasD c.p (dy j) (c.f.J ∘ c.H)
      (D (dy j) c.f.J c.target + D (dy j) c.correction c.p * D db c.f.J c.target) :=
    ⟨(by rw [← c.H_center] at hd; exact hd.comp _ (c.H_D db).diff),c.transfer hd _⟩
  have hc := he.sub (c.flat_J j)
  change D (dy j) (fun z => (c.ε^106)⁻¹ • ((c.f.J ∘ c.H) z - c.J z)) c.p -
    ((c.ε^106)⁻¹ * D (dy j) c.correction c.p) * D db c.f.J c.target = _
  rw [(scaled_derivative hc.diff _ _).value,hc.value,smul_eq_mul]
  ring

theorem ratio (j : Fin 2) :
    Uniform 𝓕 (fun c : Σ₀ => partialD (.y j) c.f.J c.target / Real.sqrt (c.f.J c.target)) := by
  apply (sqrt_inverse.mul (J_side j)).congr
  refine Eventually.of_forall fun c => ?_
  dsimp only
  have hd : DifferentiableAt ℝ c.f.J c.target := (c.point.valid.J_D db).diff
  rw [PressureEnergy.partial_eq hd,div_mul_eq_mul_div,← mul_assoc,
    mul_inv_cancel₀ (pow_pos c.pos _).ne',one_mul]
  rfl

theorem side (j : Fin 2) :
    Uniform 𝓕 (fun c : Σ₀ => partialD (.y j) (fun z => (c.f.frame z).d j) c.target) := by
  have hd := along_d (i := i) (ρ := ρ) (L := L) (B := B) (some j.succ) j
  apply hd.der.congr
  filter_upwards [hd.diff] with c hc
  rw [PressureEnergy.partial_eq hc]
  rfl

theorem normal :
    Uniform 𝓕 (fun c : Σ₀ => partialD .a (fun z => (c.f.frame z).σ) c.target) := by
  have hd := along_drift (i := i) (ρ := ρ) (L := L) (B := B) (some 0)
  apply hd.der.congr
  filter_upwards [hd.diff] with c hc
  rw [PressureEnergy.partial_eq hc]
  rfl

theorem uniform_quantities :
    Uniform 𝓕 (fun c : Σ₀ => quantities (PressureEnergy.Solution.graph c.f id 0) c.target) := by
  have hb := (along_base (i := i) (ρ := ρ) (L := L) (B := B) none).val
  have h₁ : Uniform 𝓕 (fun c : Σ₀ => fun j => (c.f.frame c.target).d j) :=
    Uniform.pi fun j => (along_d none j).val
  have h₂ : Uniform 𝓕 (fun c : Σ₀ => fun j =>
      partialD (.y j) c.f.J c.target / Real.sqrt (c.f.J c.target)) := Uniform.pi ratio
  have h₃ : Uniform 𝓕 (fun c : Σ₀ => ∑ j, partialD (.y j) (fun z => (c.f.frame z).d j) c.target) :=
    ((side 0).add (side 1)).congr (Eventually.of_forall fun c => by simp only [Fin.sum_univ_two])
  exact h₁.prod (h₂.prod ((hb.sub normal).prod (hb.sub h₃)))

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
