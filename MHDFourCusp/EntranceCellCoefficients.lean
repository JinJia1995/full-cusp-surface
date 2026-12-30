import MHDFourCusp.EntranceCellGradient

/-!
# Bounded derivatives of the low order multiplier coefficients

The row in σ carries a factor ε⁻¹. Apply this factor to the residual
V and the two transverse columns W before differentiating. Both the
reference and the weighted error retain bounded derivatives.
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

namespace Along
variable {I X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter I} {x : I → X} {a : X} {f : I → X → E × F}

theorem fst (h : Along l x a f) : Along l x a (fun c z => (f c z).1) :=
  h.linear (ContinuousLinearMap.fst ℝ E F)
theorem snd (h : Along l x a f) : Along l x a (fun c z => (f c z).2) :=
  h.linear (ContinuousLinearMap.snd ℝ E F)
end Along

open MHD.PressureRows (D)
namespace Sample
variable (c : Sample i ρ L B)

local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => incoming i ρ L B
local notation "X" => PlaneEquations.Point
open MHD.Divergence (dx dt)
open MHD.CartesianEnergy (Word spaceJet appendWord)

open MHD.PressureWord (state)
open MHD.PressureRows (Args Slopes)

theorem native {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Σ₀ → Space 2 → E} (hd : ∀ c, DifferentiableAt ℝ (f c) c.target)
    (h : ∀ k : PressureWord.Index, Along 𝓕 p (e k) (fun c => f c ∘ c.H))
    (k : PressureWord.Index) : Along 𝓕 target (e k) f :=
  ⟨Eventually.of_forall hd,(h k).val.congr (Eventually.of_forall fun c =>
    congrArg (f c) c.H_center),unchange hd (fun j => (h j).der) k⟩

theorem along_packed (k : PressureWord.Index) :
    Along 𝓕 target (e k) (fun c : Σ₀ => state c.f) :=
  native (fun c => c.point.packed.differentiableAt (by simp)) along_current k

def res (z : Space 2) := c.ε⁻¹ • (state c.f z).2.2

theorem along_res (k : PressureWord.Index) :
    Along 𝓕 target (e k) (res (i := i) (ρ := ρ) (L := L) (B := B)) := by
  refine native (f := res) (fun c =>
    (differentiableAt_const c.ε⁻¹).smul
      (c.point.packed.differentiableAt (by simp)).snd.snd) ?_ k
  intro j
  have h₁ := lift (i := i) (ρ := ρ) (L := L) (B := B) (e j) (along_scaled_V _)
  have h₂ := ((Along.const (εpow 4)).mul (along_inverse (e j))).smul
    (along_change (i := i) (ρ := ρ) (L := L) (B := B) j).snd.snd
  apply ((h₁.prod (Along.const (Uniform.const _ (0:PressureRows.Bundle)))).add h₂).congr
  refine Eventually.of_forall fun c => ?_
  filter_upwards [c.J_near] with z hj
  change _ = c.ε⁻¹ • (c.current z).2.2
  rw [← c.undo_eq hj,Prod.snd_add,Prod.snd_add,smul_add]
  have hh : c.ε⁻¹ * (c.ε^5 * (c.ε^102 * (c.J z)⁻¹)) = c.ε^4 * (c.ε^102 * (c.J z)⁻¹) := by
    rw [← mul_assoc,show (5:ℕ) = 4+1 by decide,pow_succ',inv_mul_cancel_left₀ c.pos.ne']
  simp only [reference,planeState,Prod.smul_mk,smul_zero,undo,smul_smul,hh]

theorem along_args (k : PressureWord.Index) :
    Along 𝓕 target (e k) (fun c : Σ₀ => c.f.args) :=
  (along_packed k).fst.prod (along_packed k).snd.fst.snd

theorem args_limit : Tendsto (fun c : Σ₀ => c.f.args c.target) 𝓕 (𝓝 (rest,0)) := by
  have he := (read_smooth i).continuousAt.tendsto.comp
    (actual_limit (i := i) (ρ := ρ) (L := L) (B := B))
  rw [read_axis] at he
  apply (he.fst_nhds.prodMk_nhds he.snd_nhds.fst_nhds.snd_nhds).congr'
  refine Eventually.of_forall fun c => ?_
  dsimp only [Function.comp_apply]
  rw [c.read_current.self_of_nhds,current,c.H_center]
  rfl

theorem along_d (k : PressureWord.Index) (j : Fin 2) :
    Along 𝓕 target (e k) (fun c : Σ₀ => fun z => (c.f.frame z).d j) := by
  have hh := (fixedSelection i).branch.smooth.self_of_nhds.1
  have hd : ContDiffAt ℝ ∞ (D (PressureRows.axis j) (fixedSelection i).e.speed) (rest,0) :=
    (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact (along_args k).smooth args_limit hd

theorem along_M (k : PressureWord.Index) :
    Along 𝓕 target (e k) (fun c : Σ₀ => fun z => (c.f.frame z).M) := by
  have hh := (fixedSelection i).branch.smooth.self_of_nhds.1
  have hm : ContDiffAt ℝ ∞ (fixedSelection i).e.M (rest,0) :=
    (pencil_smooth _ rest_oblique.1 0).sub
      (hh.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ State)))
  exact (along_args k).smooth args_limit hm

theorem along_drift (k : PressureWord.Index) :
    Along 𝓕 target (e k) (fun c : Σ₀ => fun z => (c.f.frame z).σ) := by
  have hr := along_res (i := i) (ρ := ρ) (L := L) (B := B) k
  have hc (j : Fin 2) := (along_args (i := i) (ρ := ρ) (L := L) (B := B) k).fst.smooth
    args_limit.fst_nhds (symbol_smooth j.succ rest_oblique.1)
  have hw (j : Fin 2) := hr.snd.linear (ContinuousLinearMap.proj j)
  have hh := (along_M k).apply hr.fst
  have ht := hh.add (((hc 0).apply (hw 0)).add ((hc 1).apply (hw 1)))
  apply ((Along.const (Uniform.const _ (0:ℝ))).sub (ht.linear (fixedSelection i).e.ℓ)).congr
  refine Eventually.of_forall fun c => Eventually.of_forall fun z => ?_
  change 0 - (fixedSelection i).e.ℓ
      ((c.f.frame z).M (c.ε⁻¹ • (c.f.frame z).V) +
      ((c.f.frame z).D 0 (c.ε⁻¹ • (c.f.frame z).W 0) +
      (c.f.frame z).D 1 (c.ε⁻¹ • (c.f.frame z).W 1))) =
    -(c.ε⁻¹ * (fixedSelection i).e.ℓ (c.f.frame z).G)
  rw [PressureRows.Frame.G,PressureRows.Frame.div,Fin.sum_univ_two,zero_sub,
    map_smul,map_smul,map_smul,← smul_add,← smul_add,map_smul,smul_eq_mul]

theorem along_base (k : PressureWord.Index) :
    Along 𝓕 target (e k) (fun c : Σ₀ => fun z => (c.f.frame z).ΛU (c.f.frame z).V) := by
  have hv := (along_packed (i := i) (ρ := ρ) (L := L) (B := B) k).snd.snd.fst
  have hs := (fixedSelection i).branch.smooth.self_of_nhds.1
  have hd := (along_args (i := i) (ρ := ρ) (L := L) (B := B) k).smooth args_limit
    (hs.fderiv_right (m := ∞) (by simp))
  exact hd.apply (hv.prod (Along.const (Uniform.const _ (0:Slopes))))

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
