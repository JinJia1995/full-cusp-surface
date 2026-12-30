import MHDFourCusp.TiltedValuePolar

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp
open PressureRows (Eigen Data HasD Slopes Axis)

def unpackValue (z : Q) : Data :=
  { U := z.1, J := z.2.1.1, K := z.2.1.2, V := z.2.2.1, W := z.2.2.2 }

theorem pack_unpackValue (z : Q) : pack (unpackValue z) = z := by
  rcases z with ⟨u,⟨j,k⟩,v,w⟩
  rfl

def valueProjection (e : Eigen) (v : State) (z : Q) : State :=
  let f := ValueRate.rhs (symbols e) z
  f.1 - f.2 • v

theorem value_rhs_arbitrary_fixed_projection (e : Eigen) (d h : Data)
    (he : e.Regular (d.U,d.K)) (hu : d.U ∈ Ω) :
    HasD (pack d) (pack h) (valueProjection e d.V)
      ((e.frame d).polarizedValueDerivative h) := by
  let p := pack d
  let w := pack h
  let q := e.frame d
  let U : Q →L[ℝ] State := ContinuousLinearMap.fst ℝ _ _
  let KJ : Q →L[ℝ] (ℝ × Slopes) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let J : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp KJ
  let K : Q →L[ℝ] Slopes := (ContinuousLinearMap.snd ℝ _ _).comp KJ
  let HW : Q →L[ℝ] (State × (Axis → State)) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let V : Q →L[ℝ] State := (ContinuousLinearMap.fst ℝ _ _).comp HW
  let W : Axis → Q →L[ℝ] State := fun i =>
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).comp HW
  have hid : HasD p w (fun z : Q => z) w :=
    ⟨differentiableAt_id, by simp [PressureRows.D]⟩
  have hU : HasD p w (fun z => (unpackValue z).U) h.U := hid.linear U
  have hJ : HasD p w (fun z => (unpackValue z).J) h.J := hid.linear J
  have hK : HasD p w (fun z => (unpackValue z).K) h.K := hid.linear K
  have hV : HasD p w (fun z => (unpackValue z).V) h.V := hid.linear V
  have hW (i : Axis) : HasD p w (fun z => (unpackValue z).W i) (h.W i) := hid.linear (W i)
  have hf := hU.prod hK
  have hR := (he.vector_D h).comp (z := p) (a := w) (f := fun z : Q => ((unpackValue z).U, (unpackValue z).K)) hf
  have hΛ := (he.speed_D h).comp (z := p) (a := w) (f := fun z : Q => ((unpackValue z).U, (unpackValue z).K)) hf
  have hM := (he.matrix_D hu h).comp (z := p) (a := w) (f := fun z : Q => ((unpackValue z).U, (unpackValue z).K)) hf
  have hDi (i : Axis) := (HasD.eval
    ((symbol_smooth i.succ hu).differentiableAt (by simp)) h.U).comp (z := p) (a := w) (f := fun z : Q => (unpackValue z).U) hU
  have hdiv : HasD p w (fun z => (e.frame (unpackValue z)).div (unpackValue z).W)
      (q.change h.U + q.div h.W) := by
    apply (HasD.sum fun i => (hDi i).apply (hW i)).change
    rw [Finset.sum_add_distrib]
    rfl
  have hG : HasD p w (fun z => (e.frame (unpackValue z)).G) (q.G' h) := by
    apply ((hM.apply hV).add hdiv).change
    rw [PressureRows.Frame.G',add_assoc _ (q.change _)]
    rfl
  have hS : HasD p w (fun z => (e.frame (unpackValue z)).σ) (q.σ' h) :=
    hG.linear (-e.ℓ)
  have hF : HasD p w (fun z => (e.frame (unpackValue z)).F) (q.F' h) := by
    apply (hR.add (hJ.smul hV)).change
    rw [PressureRows.Frame.F',add_assoc]
    rfl
  have hA := (((HasD.const p w (0 : State)).sub hG).sub (hS.smul hF))
  have hB := hΛ.sub (hJ.smul hS)
  have hp := hA.sub (hB.smul (HasD.const p w d.V))
  have hp' := hp.congr (g := valueProjection e d.V) (Filter.Eventually.of_forall fun z => by
    rcases z with ⟨uz,⟨j,k⟩,vz,wz⟩
    simp only [zero_sub,smul_eq_mul]
    rfl)
  apply hp'.change
  simp only [PressureRows.Frame.polarizedValueDerivative,zero_sub,smul_zero,add_zero,smul_eq_mul]
  change -q.G' h - (q.σ' h • q.F + q.σ • q.F' h) -
      (q.Λ' h - (h.J * q.σ + q.J * q.σ' h)) • q.V = _
  module

end MHDFourCusp.MHD.PressureWord
