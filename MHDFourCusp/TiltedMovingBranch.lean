import MHDFourCusp.TiltedMovingRotated

/-!
# Identification of the physical magnetosonic family and normalization

The sign of the relative speed and the side of the Alfvén speed are
preserved from the rest state. The comparison is made in the unit
normal direction. The original pressure row has a signed, nonzero
scale, with no absolute-value replacement.
-/
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureRows (Eigen Args)
open Collar (fixedEigen)
open scoped ContDiff

def physicalColumn (i : Family) (x : Args) :=
  (gamma * x.1 p / Pressure.slope i) • (fixedEigen i).vector x
def amplitude (ε : ℝ) (i : Family) (x : Args) :=
  ε * Pressure.slope i / (gamma * x.1 p)

variable {i : Family} {x : Args} {ε : ℝ}

theorem column_pressure (reg : (fixedEigen i).Regular x) :
    physicalColumn i x p = gamma * x.1 p := by
  have row := (Terminal.fixedSelection i).branch.signed
  have norm := reg.unit.self_of_nhds
  rw [show (fixedEigen i).ℓ = Pressure.row (Pressure.slope i) from row] at norm
  change (Pressure.slope i)⁻¹ * (fixedEigen i).vector x p = 1 at norm
  change gamma * x.1 p / Pressure.slope i * (fixedEigen i).vector x p = _
  rw [div_eq_mul_inv,mul_assoc,norm,mul_one]

theorem amplitude_ne (he : 0 < ε) (i : Family) (hu : x.1 ∈ Ω) :
    amplitude ε i x ≠ 0 :=
  div_ne_zero (mul_ne_zero he.ne' (Pressure.slope_ne i)) (mul_pos gamma_pos hu).ne'

theorem scaled_column (ε : ℝ) (i : Family) (hu : x.1 ∈ Ω) :
    ((fixedEigen i).scaled ε).vector x = amplitude ε i x • physicalColumn i x := by
  change ε • (fixedEigen i).vector x = _
  rw [physicalColumn,smul_smul]
  have nz := (mul_pos gamma_pos hu).ne'
  have s := Pressure.slope_ne i
  have h : amplitude ε i x * (gamma * x.1 p / Pressure.slope i) = ε := by
    unfold amplitude
    field_simp
  rw [h]

theorem column_eigen (reg : (fixedEigen i).Regular x) :
    symbol x.1 (unit x.2) (physicalColumn i x) =
      homogeneous (fixedEigen i) x.1 (unit x.2) • physicalColumn i x := by
  have hn : unit x.2 0 ≠ 0 := by rw [unit_zero]; exact (inv_pos.mpr (length_pos _)).ne'
  have reg' : (fixedEigen i).Regular (x.1,slope (unit x.2)) := by rw [slope_unit]; exact reg
  have eq := homogeneous_eigen hn reg'
  rw [slope_unit] at eq
  rw [physicalColumn,map_smul,eq,smul_comm]

theorem column_simple (hu : x.1 ∈ Ω) (simple :
    LinearMap.ker ((fixedEigen i).M x).toLinearMap =
      Submodule.span ℝ ({(fixedEigen i).vector x} : Set State)) (r : State)
    (eig : symbol x.1 (unit x.2) r = homogeneous (fixedEigen i) x.1 (unit x.2) • r) :
    ∃ t : ℝ, t • physicalColumn i x = r := by
  have hn : unit x.2 0 ≠ 0 := by rw [unit_zero]; exact (inv_pos.mpr (length_pos _)).ne'
  rw [symbol_eq _ hn,ContinuousLinearMap.smul_apply,homogeneous,slope_unit,← smul_smul] at eig
  have mem : r ∈ LinearMap.ker ((fixedEigen i).M x).toLinearMap := by
    change (fixedEigen i).M x r = 0
    rw [Eigen.M,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,sub_eq_zero]
    exact smul_right_injective State hn eig
  rw [simple,Submodule.mem_span_singleton] at mem
  obtain ⟨t,ht⟩ := mem
  have ne := div_ne_zero (mul_pos gamma_pos hu).ne' (Pressure.slope_ne i)
  exact ⟨t/(gamma*x.1 p/Pressure.slope i),by
    rw [physicalColumn,smul_smul,div_mul_cancel₀ _ ne,ht]⟩

theorem unit_continuous : Continuous unit := by
  have h : Continuous normal := by
    apply continuous_pi
    intro j
    cases j using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact (continuous_apply j).neg
  have length' : Continuous length := by unfold length; fun_prop
  exact (length'.inv₀ fun K => (length_pos K).ne').smul h

theorem relative_continuous {e : Eigen} (hs : ContinuousAt e.speed x) :
    ContinuousAt (relative e) x := by
  have hu := (unit_continuous.comp continuous_snd).continuousAt (x := x)
  have speed : (fun y : Args => homogeneous e y.1 (unit y.2)) =
      fun y => unit y.2 0 * e.speed y := by
    funext y
    rw [homogeneous,slope_unit]
  change ContinuousAt ((fun y : Args => homogeneous e y.1 (unit y.2)) -
    (fun y => velocity (unit y.2) y.1)) x
  rw [speed]
  have a (j : Fin 3) := (continuousAt_pi.mp hu) j
  have b (j : Fin 3) := (a j).mul ((coord_smooth (v j) x.1).continuousAt.comp
    (show ContinuousAt Prod.fst x from continuousAt_fst))
  simp only [velocity,Fin.sum_univ_three]
  exact ((a 0).mul hs).sub (((b 0).add (b 1)).add (b 2))

theorem alfven_continuous (hu : x.1 ∈ Ω) :
    ContinuousAt (fun y : Args => alfvenSq (unit y.2) y.1) x := by
  have h := (unit_continuous.comp continuous_snd).continuousAt (x := x)
  have b (j : Fin 3) := ((continuousAt_pi.mp h) j).mul
    ((coord_smooth (mag j) x.1).continuousAt.comp (show ContinuousAt Prod.fst x from continuousAt_fst))
  have field : ContinuousAt (fun y : Args => magnetic (unit y.2) y.1) x := by
    simp only [magnetic,Fin.sum_univ_three]
    exact ((b 0).add (b 1)).add (b 2)
  exact (field.pow 2).div ((rho_smooth hu).continuousAt.comp continuousAt_fst) (rho_pos hu).ne'

theorem rest_unit (u : State) :
    velocity (unit 0) u = u (v 0) ∧ magnetic (unit 0) u = u (mag 0) := by
  have one : unit 0 = Pi.single 0 1 := by
    funext j
    fin_cases j <;> simp [unit,normal,length,Pi.single_apply] <;> rfl
  simp [one,velocity,magnetic,Pi.single_apply]

theorem branch_sign (i : Family) :
    ∀ᶠ x : Args in 𝓝 (MHD.rest,0), 0 < i.sign * relative (fixedEigen i) x ∧
      0 < i.branch * ((relative (fixedEigen i) x)^2 - alfvenSq (unit x.2) x.1) := by
  let y : Args := (MHD.rest,0)
  have eq : relative (fixedEigen i) y = relSpeed i MHD.rest := by
    change homogeneous (fixedEigen i) MHD.rest (unit 0) - velocity (unit 0) MHD.rest = _
    have flat : (fixedEigen i).speed (MHD.rest,0) = eigenvalue i MHD.rest :=
      (Terminal.fixedSelection i).branch.flat.self_of_nhds.1
    rw [homogeneous,slope_unit,unit_zero,flat,eigenvalue,(rest_unit _).1]
    simp [length]
  have mag : alfvenSq (unit y.2) y.1 = alfven MHD.rest := by
    change alfvenSq (unit 0) MHD.rest = _
    rw [alfvenSq,(rest_unit _).2]; rfl
  have speed : ContinuousAt (fixedEigen i).speed y :=
    (Terminal.fixedSelection i).branch.smooth.self_of_nhds.1.continuousAt
  have c := relative_continuous speed
  have a : ContinuousAt (fun x => i.sign * relative (fixedEigen i) x) y :=
    continuousAt_const.mul c
  have b : ContinuousAt (fun x => i.branch *
      ((relative (fixedEigen i) x)^2 - alfvenSq (unit x.2) x.1)) y :=
    continuousAt_const.mul ((c.pow 2).sub (alfven_continuous rest_oblique.1))
  have h₁ : 0 < i.sign * relative (fixedEigen i) y := by rw [eq]; exact sign_relSpeed i rest_oblique
  have h₂ : 0 < i.branch * ((relative (fixedEigen i) y)^2 - alfvenSq (unit y.2) y.1) := by
    rw [eq,mag,relSpeed_sq i rest_oblique]
    exact (sqSpeed_order i rest_oblique).2
  exact (continuousAt_const.eventually_lt a h₁).and (continuousAt_const.eventually_lt b h₂)

#print axioms scaled_column
#print axioms column_eigen
#print axioms column_simple
#print axioms branch_sign
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave
end
