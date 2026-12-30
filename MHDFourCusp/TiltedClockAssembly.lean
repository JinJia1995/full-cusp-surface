import MHDFourCusp.TiltedTimeJoint

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open Column (Coeff Dir)

def clockScale (r : ℝ) (h : TimeData) : TimeData :=
  ⟨r * h.j, (fun i => r * h.k i), r • h.v, (fun i => r • h.w i)⟩

def clockInput (a : Fin 2 → ℝ) (h : TimeData) : Dir (Fin 2) → TimeData
  | .t => h
  | .a => clockScale 0 h
  | .y i => clockScale (-a i) h

theorem s_clockScale (c : TimeCoeff) (r : ℝ) (h : TimeData) :
    c.s (clockScale r h) = r * c.s h := by
  simp only [Coeff.s,clockScale, Fin.sum_univ_two,map_add,map_smul,smul_eq_mul]
  ring

theorem clockRaw_fine (c : TimeCoeff) (a : Fin 2 → ℝ) (h : TimeData) :
    explicitJTimeFine c (clockInput a h) =
      ⟨h.v - clockD c a h.v + (∑ i, (a i * c.s h) • c.Ri i),
        (fun i => a i • h.v), (fun i => -a i * c.s h)⟩ := by
  rw [timeFine_explicitJ]
  have hv : c.along (fun j => (clockInput a h j).v) +
      (∑ i, c.D i (clockInput a h (.y i)).v) -
      (∑ i, c.s (clockInput a h (.y i)) • c.Ri i) =
      h.v - clockD c a h.v + (∑ i, (a i * c.s h) • c.Ri i) := by
    have hD : clockD c a h.v = ∑ i, a i • c.D i h.v := by
      simp only [clockD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
    rw [hD]
    simp only [clockInput]
    simp only [s_clockScale]
    simp only [Coeff.along,clockInput,clockScale, Fin.sum_univ_two,
      map_smul,zero_smul,smul_zero,add_zero]
    module
  rw [hv]
  have hb : (fun i => -(clockInput a h (.y i)).v) = fun i => a i • h.v := by
    funext i
    simp [clockInput,clockScale]
  have hk : (fun i => c.s (clockInput a h (.y i))) = fun i => -a i * c.s h := by
    funext i
    exact s_clockScale c _ h
  rw [hb,hk]

theorem clockRaw_images (c : TimeCoeff) (a : Fin 2 → ℝ) (h : TimeData)
    (hV : c.ℓ c.V = 0) (hw : ∀ i, c.ℓ (h.w i) = 0)
    (hr : ∀ i, c.M (c.Ri i) = c.C i c.R) :
    Coupling.imageZ c (explicitJTimeFine c (clockInput a h)) =
      clockρ c a • c.M h.v - clockC c a (c.ℓ (c.Z h) • c.R) ∧
    ∀ i, Coupling.imageB c (explicitJTimeFine c (clockInput a h)) i =
      a i • (c.P (c.Z h) - clockT c (c.Y h)) := by
  rw [clockRaw_fine]
  have hs := c.s_eq h hV hw
  constructor
  · have hC : ∀ i, c.C i (a i • h.v) =
        a i • c.D i h.v + (a i * c.d i) • h.v := by
      intro i
      rw [map_smul,Coeff.C_apply,smul_add,smul_smul]
    have hD : clockD c a h.v = ∑ i, a i • c.D i h.v := by
      simp only [clockD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
    have hA : clockC c a (c.ℓ (c.Z h) • c.R) =
        ∑ i, a i • c.C i (c.ℓ (c.Z h) • c.R) := by
      simp only [clockC,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
    simp only [Coupling.imageZ,hD,hA,clockρ,hC,Fin.sum_univ_two,
      map_sub,map_add,map_smul,hs,hr]
    module
  · intro i
    change c.M (a i • h.v) - (-a i * c.s h) • c.R =
      a i • (c.P (c.Z h) - clockT c (c.Y h))
    rw [hs]
    change c.M (a i • h.v) - (-a i * -c.ℓ (c.Z h)) • c.R =
      a i • (c.M h.v + clockT c (c.Y h) - c.ℓ (c.Z h) • c.R - clockT c (c.Y h))
    simp only [map_smul]
    module

theorem clockRaw_joint_formula (c : TimeCoeff) (a : Fin 2 → ℝ) (h : TimeData)
    (hV : c.ℓ c.V = 0) (hw : ∀ i, c.ℓ (h.w i) = 0)
    (hr : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (E : Fin 2 → State) (hmix : ∀ i,
      c.Y h i = E i + a i • (c.P (c.Z h) - clockd c (c.Y h))) :
    Coupling.imageZ c (explicitJTimeFine c (clockInput a h)) =
      c.Z h - clockD c a (c.Z h) - clockρ c a • clockT c E + clockC c a (clockd c E) :=
  (clockRaw_images c a h hV hw hr).1.trans (time_mixed_elimination c a h E hmix)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
