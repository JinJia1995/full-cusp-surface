import MHDFourCusp.TiltedMovingBranch

/-!
# Signed pressure normalization of a general physical eigenvector
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureRows (Eigen Args)


open scoped ContDiff
open PressureRows (Eigen)

def physicalColumn (e₀ : Eigen) (d₀ : ℝ) (x : Args) :=
  (gamma * x.1 p / d₀) • e₀.vector x
def amplitude (ε : ℝ) (d₀ : ℝ) (x : Args) :=
  ε * d₀ / (gamma * x.1 p)

variable {e₀ : Eigen} {d₀ : ℝ} {x : Args} {ε : ℝ}

theorem column_pressure (row : e₀.ℓ = Pressure.row d₀) (reg : e₀.Regular x) :
    physicalColumn e₀ d₀ x p = gamma * x.1 p := by
  have norm := reg.unit.self_of_nhds
  rw [show e₀.ℓ = Pressure.row (d₀) from row] at norm
  change (d₀)⁻¹ * e₀.vector x p = 1 at norm
  change gamma * x.1 p / d₀ * e₀.vector x p = _
  rw [div_eq_mul_inv,mul_assoc,norm,mul_one]

theorem amplitude_ne (he : 0 < ε) (hd₀ : d₀ ≠ 0) (hu : x.1 ∈ Ω) :
    amplitude ε d₀ x ≠ 0 :=
  div_ne_zero (mul_ne_zero he.ne' (hd₀)) (mul_pos gamma_pos hu).ne'

theorem scaled_column (ε : ℝ) (e₀ : Eigen) (hd₀ : d₀ ≠ 0) (hu : x.1 ∈ Ω) :
    (e₀.scaled ε).vector x = amplitude ε d₀ x • physicalColumn e₀ d₀ x := by
  change ε • e₀.vector x = _
  rw [physicalColumn,smul_smul]
  have nz := (mul_pos gamma_pos hu).ne'
  have s := hd₀
  have h : amplitude ε d₀ x * (gamma * x.1 p / d₀) = ε := by
    unfold amplitude
    field_simp
  rw [h]

theorem column_eigen (reg : e₀.Regular x) :
    symbol x.1 (unit x.2) (physicalColumn e₀ d₀ x) =
      homogeneous e₀ x.1 (unit x.2) • physicalColumn e₀ d₀ x := by
  have hn : unit x.2 0 ≠ 0 := by rw [unit_zero]; exact (inv_pos.mpr (length_pos _)).ne'
  have reg' : e₀.Regular (x.1,slope (unit x.2)) := by rw [slope_unit]; exact reg
  have eq := homogeneous_eigen hn reg'
  rw [slope_unit] at eq
  rw [physicalColumn,map_smul,eq,smul_comm]

theorem column_simple (hd₀ : d₀ ≠ 0) (hu : x.1 ∈ Ω) (simple :
    LinearMap.ker (e₀.M x).toLinearMap =
      Submodule.span ℝ ({e₀.vector x} : Set State)) (r : State)
    (eig : symbol x.1 (unit x.2) r = homogeneous e₀ x.1 (unit x.2) • r) :
    ∃ t : ℝ, t • physicalColumn e₀ d₀ x = r := by
  have hn : unit x.2 0 ≠ 0 := by rw [unit_zero]; exact (inv_pos.mpr (length_pos _)).ne'
  rw [symbol_eq _ hn,ContinuousLinearMap.smul_apply,homogeneous,slope_unit,← smul_smul] at eig
  have mem : r ∈ LinearMap.ker (e₀.M x).toLinearMap := by
    change e₀.M x r = 0
    rw [Eigen.M,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,sub_eq_zero]
    exact smul_right_injective State hn eig
  rw [simple,Submodule.mem_span_singleton] at mem
  obtain ⟨t,ht⟩ := mem
  have ne := div_ne_zero (mul_pos gamma_pos hu).ne' (hd₀)
  exact ⟨t/(gamma*x.1 p/d₀),by
    rw [physicalColumn,smul_smul,div_mul_cancel₀ _ ne,ht]⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.column_pressure
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.amplitude_ne
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.scaled_column
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.column_eigen
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.column_simple
