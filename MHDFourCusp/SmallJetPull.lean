import MHDFourCusp.SmallJetPlane

/-!
# The small first derivatives after the change of pressure label

We remove the spacing row J and scale the other rows by ε⁻¹ or ε⁻².
We can then use the same inverse change of coordinates for all four
directions. For J itself only the difference of the new and old
spacings can be scaled in this way. The derivative of the change of
label multiplies the unscaled normal derivative of J.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Sample
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (D HasD Slopes Bundle db)
open MHD.PressureWord (Q state normalIndex)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
variable (c : Sample i ρ L B)

local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => incoming i ρ L B

abbrev SmallRows := (State × Slopes) × State × Bundle

def smallRows (ε : ℝ) : Q →L[ℝ] SmallRows :=
  let p := ContinuousLinearMap.fst ℝ State ((ℝ × Slopes) × State × Bundle)
  let r := ContinuousLinearMap.snd ℝ State ((ℝ × Slopes) × State × Bundle)
  let g := (ContinuousLinearMap.fst ℝ _ _).comp r
  let k := (ContinuousLinearMap.snd ℝ _ _).comp g
  ((ε⁻¹ • p).prod (ε⁻¹ • k)).prod ((ε^2)⁻¹ • (ContinuousLinearMap.snd ℝ _ _).comp r)

theorem smallRows_eval (ε : ℝ) (q : Q) :
    smallRows ε q = ((ε⁻¹ • q.1,ε⁻¹ • q.2.1.2),(ε^2)⁻¹ • q.2.2) := rfl

def centered (z : Space 2) :=
  smallRows c.ε (state c.f z) - ((c.ε⁻¹ • rest,0),0)

theorem centered_D (k : PressureWord.Index) :
    HasD c.target (e k) c.centered (smallRows c.ε (PressureWord.gradient (state c.f) c.target k)) := by
  have h := (HasD.eval (c.point.packed.differentiableAt (by simp)) (e k)).linear (smallRows c.ε)
  exact (h.sub (HasD.const c.target (e k) ((c.ε⁻¹ • rest,0),0))).change (sub_zero _)

theorem along_small_reference (k : PressureWord.Index) :
    Along 𝓕 p (e k) (fun c : Σ₀ => fun z =>
      smallRows c.ε (c.reference z) - ((c.ε⁻¹ • rest,0),0)) := by
  have hu := lift (i := i) (ρ := ρ) (L := L) (B := B) (e k) (along_Z₁ _)
  have hv := lift (i := i) (ρ := ρ) (L := L) (B := B) (e k) (along_scaled₂_V _)
  apply ((hu.prod (Along.const (Uniform.const _ (0:Slopes)))).prod
    (hv.prod (Along.const (Uniform.const _ (0:Bundle))))).congr
  refine Eventually.of_forall fun c => Eventually.of_forall fun z => ?_
  simp only [smallRows_eval,reference,planeState,Z₁,smul_sub,Prod.smul_mk,
    Prod.mk_sub_mk,smul_zero,sub_zero]

theorem along_small_change (k : PressureWord.Index) :
    Along 𝓕 p (e k) (fun c : Σ₀ => fun z => smallRows c.ε (c.undo z (c.change z))) := by
  have h := along_change (i := i) (ρ := ρ) (L := L) (B := B) k
  have he := Along.const (εpow (i := i) (ρ := ρ) (L := L) (B := B) 105)
    (x := p) (a := e k)
  have hr := ((Along.const (εpow 3)).mul (along_inverse (e k))).smul h.snd.snd
  apply (((he.smul h.fst).prod (he.smul h.snd.fst.snd)).prod hr).congr
  refine Eventually.of_forall fun c => Eventually.of_forall fun z => ?_
  have hu : c.ε⁻¹ * c.ε^106 = c.ε^105 := by
    rw [show (106:ℕ) = 105+1 by decide,pow_succ',inv_mul_cancel_left₀ c.pos.ne']
  have hv : (c.ε^2)⁻¹ * (c.ε^5 * (c.ε^102 * (c.J z)⁻¹)) =
      c.ε^3 * (c.ε^102 * (c.J z)⁻¹) := by
    rw [← mul_assoc,show (5:ℕ) = 2+3 by decide,pow_add,
      inv_mul_cancel_left₀ (pow_pos c.pos 2).ne']
  simp only [smallRows_eval,undo,smul_smul,hu,hv]

theorem along_centered (k : PressureWord.Index) :
    Along 𝓕 target (e k) (centered (i := i) (ρ := ρ) (L := L) (B := B)) := by
  refine native (f := centered) (fun c => (c.centered_D k).diff) ?_ k
  intro j
  apply ((along_small_reference j).add (along_small_change j)).congr
  refine Eventually.of_forall fun c => ?_
  filter_upwards [c.J_near] with z hz
  change _ = smallRows c.ε (c.current z) - _
  rw [← c.undo_eq hz,map_add,sub_add_eq_add_sub]

theorem small_gradients (k : PressureWord.Index) :
    Uniform 𝓕 (fun c : Σ₀ => smallRows c.ε (PressureWord.gradient (state c.f) c.target k)) :=
  (along_centered k).der.congr (Eventually.of_forall fun c => (c.centered_D k).value)

def labelRow : Q →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

def labelChange (z : Space 2) := c.ε⁻¹ * (labelRow (c.current z) - c.J z)

theorem along_labelChange (k : PressureWord.Index) :
    Along 𝓕 p (e k) (labelChange (i := i) (ρ := ρ) (L := L) (B := B)) := by
  have h := (along_change (i := i) (ρ := ρ) (L := L) (B := B) k).snd.fst.fst
  apply (((Along.const (εpow 105)).mul (along_spacing (e k))).mul h).congr
  refine Eventually.of_forall fun c => ?_
  filter_upwards [c.J_near] with z hz
  have he : c.ε⁻¹ * c.ε^106 = c.ε^105 := by
    rw [show (106:ℕ) = 105+1 by decide,pow_succ',inv_mul_cancel_left₀ c.pos.ne']
  change _ = c.ε⁻¹ * ((c.current z).2.1.1 - c.J z)
  rw [← c.undo_eq hz]
  change _ = c.ε⁻¹ * (c.J z + c.ε^106 * c.J z * (c.change z).2.1.1 - c.J z)
  rw [add_sub_cancel_left,← mul_assoc,← mul_assoc,he]

theorem labelChange_D (k : PressureWord.Index) :
    D (e k) c.labelChange c.p =
      c.ε⁻¹ * ((PressureWord.gradient (state c.f) c.target k).2.1.1 +
        D (e k) c.correction c.p * (PressureWord.gradient (state c.f) c.target normalIndex).2.1.1 -
        D (e k) c.J c.p) := by
  have hd : DifferentiableAt ℝ (state c.f) c.target := c.point.packed.differentiableAt (by simp)
  have hg : DifferentiableAt ℝ c.current c.p := by
    rw [← c.H_center] at hd
    exact hd.comp c.p (c.H_D (e k)).diff
  have hj : DifferentiableAt ℝ c.J c.p := by
    have hs : DifferentiableAt ℝ c.w.J (planeProj c.p) := by
      rw [proj]
      exact c.smooth c.w.smooth_J
    exact hs.comp c.p planeProj.differentiableAt
  have hu := ((HasD.eval hg (e k)).linear labelRow).sub (HasD.eval hj (e k))
  change D (e k) (fun z => c.ε⁻¹ • (labelRow (c.current z) - c.J z)) c.p = _
  rw [(scaled_derivative hu.diff _ _).value,hu.value]
  change c.ε⁻¹ • (labelRow (D (e k) (state c.f ∘ c.H) c.p) - _) = _
  rw [c.transfer hd,map_add,map_smul]
  rfl

theorem small_label (k : PressureWord.Index) (hk : k ≠ normalIndex) :
    Uniform 𝓕 (fun c : Σ₀ => c.ε⁻¹ * (PressureWord.gradient (state c.f) c.target k).2.1.1) := by
  have hb := (Uniform.const 𝓕 labelRow).apply (gradient_bound normalIndex)
  have hc : Uniform 𝓕 (fun c : Σ₀ => c.ε⁻¹ * D (e k) c.correction c.p) := by
    apply ((εpow 105).mul (small_correction k)).congr
    refine Eventually.of_forall fun c => ?_
    dsimp only
    rw [← mul_assoc,show (106:ℕ) = 105+1 by decide,pow_succ c.ε 105,mul_inv,
      mul_inv_cancel_left₀ (pow_pos c.pos _).ne']
  apply (((along_labelChange k).der.add (unif_side_J k hk)).sub (hc.mul hb)).congr
  refine Eventually.of_forall fun c => ?_
  dsimp only
  rw [c.labelChange_D]
  change _ - _ * (PressureWord.gradient (state c.f) c.target normalIndex).2.1.1 = _
  ring

end MHDFourCusp.Terminal.EntranceCell.Sample
end
