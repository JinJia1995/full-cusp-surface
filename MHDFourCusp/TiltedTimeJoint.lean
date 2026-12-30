import MHDFourCusp.TiltedSpatialUniform
import ActualRows

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open Column (Coeff Data Dir)

abbrev TimeData := Column.Data (Fin 2) State
abbrev TimeCoeff := Coeff (Fin 2) State

def timeFineAt (c : TimeCoeff) (x : Dir (Fin 2) → TimeData) :
    Coupling.Pieces (Fin 2) State :=
  let r := StripNorm.rowError c x
  ⟨r.v, r.compat, r.k⟩

def explicitJTimeFine (c : TimeCoeff) (x : Dir (Fin 2) → TimeData) :
    Coupling.Pieces (Fin 2) State :=
  let u := timeFineAt {c with J := 1} x
  let v := timeFineAt {c with J := 0} x
  ⟨u.v-v.v, (fun i => u.compat i-v.compat i), (fun i => u.k i-v.k i)⟩

theorem timeFine_explicitJ (c : TimeCoeff) (x : Dir (Fin 2) → TimeData) :
    explicitJTimeFine c x =
      ⟨c.along (fun j => (x j).v) + (∑ i, c.D i (x (.y i)).v) -
        (∑ i, c.s (x (.y i)) • c.Ri i),
        (fun i => -(x (.y i)).v), (fun i => c.s (x (.y i)))⟩ := by
  have hv : (explicitJTimeFine c x).v =
      c.along (fun j => (x j).v) + (∑ i, c.D i (x (.y i)).v) -
        (∑ i, c.s (x (.y i)) • c.Ri i) := by
    simp only [explicitJTimeFine,timeFineAt,StripNorm.rowError,Coeff.along,Coeff.s,Coeff.C_apply,
      one_smul,zero_smul,add_zero,zero_add,sub_zero]
    abel
  have hb : ∀ i, (explicitJTimeFine c x).compat i = -(x (.y i)).v := by
    intro i
    simp only [explicitJTimeFine,timeFineAt,StripNorm.rowError,one_smul,zero_smul,sub_zero]
    abel
  have hk : ∀ i, (explicitJTimeFine c x).k i = c.s (x (.y i)) := by
    intro i
    simp only [explicitJTimeFine,timeFineAt,StripNorm.rowError,Coeff.D₀,Coeff.along,
      Coeff.s,Coeff.C_apply,one_mul,zero_mul,add_zero]
    ring
  cases h : explicitJTimeFine c x with
  | mk v b k =>
      rw [h] at hv hb hk
      change v = _ at hv
      change ∀ i, b i = _ at hb
      change ∀ i, k i = _ at hk
      rw [hv,funext hb,funext hk]

theorem time_explicitJ_rough_zero (c : TimeCoeff) (J' : ℝ)
    (x : Dir (Fin 2) → TimeData) (i : Fin 2) :
    ({c with J := J'} : TimeCoeff).ehat (StripNorm.rowError {c with J := J'} x) i =
      c.ehat (StripNorm.rowError c x) i := by
  simp only [Coeff.ehat,StripNorm.rowError,Coeff.along,Coeff.D₀,Coeff.s,Coeff.C_apply,
    smul_add,sub_smul,add_smul,smul_smul]
  module

def clockT (c : TimeCoeff) (Y : Fin 2 → State) : State := ∑ i, c.C i (Y i)
def clockd (c : TimeCoeff) (Y : Fin 2 → State) : State := ∑ i, c.d i • Y i
def clockC (c : TimeCoeff) (a : Fin 2 → ℝ) : State →L[ℝ] State := ∑ i, a i • c.C i
def clockD (c : TimeCoeff) (a : Fin 2 → ℝ) : State →L[ℝ] State := ∑ i, a i • c.D i
def clockρ (c : TimeCoeff) (a : Fin 2 → ℝ) : ℝ := 1 + ∑ i, a i * c.d i

/-- The combined coefficient after the fixed-V mixed identity has been
substituted. This is a division-free elimination, including at zero slope. -/
theorem time_mixed_elimination (c : TimeCoeff) (a : Fin 2 → ℝ) (h : TimeData)
    (E : Fin 2 → State) (hmix : ∀ i,
      c.Y h i = E i + a i • (c.P (c.Z h) - clockd c (c.Y h))) :
    clockρ c a • c.M h.v - clockC c a (c.ℓ (c.Z h) • c.R) =
      c.Z h - clockD c a (c.Z h) - clockρ c a • clockT c E + clockC c a (clockd c E) := by
  let Z := c.Z h
  let Y := c.Y h
  let L := c.P Z - clockd c Y
  have hY : Y = fun i => E i + a i • L := funext hmix
  have hT : clockT c Y = clockT c E + clockC c a L := by
    simp only [hY,clockT,clockC,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,map_add,map_smul,Finset.sum_add_distrib]
  have hd : clockρ c a • L = c.P Z - clockd c E := by
    have hp : clockd c Y = clockd c E + (∑ i, a i * c.d i) • L := by
      simp only [hY,clockd,smul_add,smul_smul,mul_comm (c.d _),
        Finset.sum_add_distrib,Finset.sum_smul]
    calc
      clockρ c a • L = L + (∑ i, a i * c.d i) • L := by
        rw [clockρ,add_smul,one_smul]
      _ = c.P Z - clockd c E := by
        change L + (∑ i, a i * c.d i) • L = _
        have hL : L = c.P Z - (clockd c E + (∑ i, a i * c.d i) • L) :=
          (show L = c.P Z - clockd c Y from rfl).trans (congrArg (c.P Z - ·) hp)
        nth_rw 1 [hL]
        abel
  have hM : c.M h.v = Z - clockT c Y := by
    change c.M h.v = (c.M h.v + clockT c Y) - clockT c Y
    abel
  have hCa : clockC c a Z = clockD c a Z + (∑ i, a i * c.d i) • Z := by
    simp only [clockC,clockD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      Coeff.C_apply,smul_add,smul_smul,Finset.sum_add_distrib,Finset.sum_smul]
  have hP : c.P Z = Z - c.ℓ Z • c.R := rfl
  have hc : clockρ c a • clockC c a L =
      clockC c a (Z - c.ℓ Z • c.R - clockd c E) :=
    ((clockC c a).map_smul _ _).symm.trans (congrArg (clockC c a) (hd.trans (by rw [hP])))
  change clockρ c a • c.M h.v - clockC c a (c.ℓ Z • c.R) = _
  rw [hM,hT,smul_sub,smul_add,hc,map_sub,map_sub,hCa]
  simp only [clockρ,add_smul,one_smul]
  abel

end MHDFourCusp.MHD.PressureWord.Recovery.Product
