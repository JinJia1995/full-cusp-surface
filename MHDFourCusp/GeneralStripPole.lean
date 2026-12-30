import MHDFourCusp.FormationPole
import MHDFourCusp.GeneralStripConclusions

/-!
# The pressure component and rank-one residue of the full field gradient
-/
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open FullAtlas (event)
open PressureRows (Args db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber

open scoped ContDiff

variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family}
    {ε M : ℝ} {T Y : Angles → ℝ} {z : Angles}
    {xc : ℝ → ℝ} {Z : Q} {H : X →L[ℝ] Q}
variable {e₀ : PressureRows.Eigen} {U₀ : State} {d₀ : ℝ}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

def BranchPole (e₀ : PressureRows.Eigen) (d₀ : ℝ) (u : Development P₀) (i : Family) (ε : ℝ) (T Y : Angles → ℝ)
    (z : Angles) (xc : ℝ → ℝ) (x : Args) (R : State) (d : ℝ) : Prop :=
  let W := angularGradient T z
  let n := Wave.unit x.2
  let waveSpeed := Wave.homogeneous e₀ x.1 n
  let P := Wave.Signed.residue e₀ d₀ x W
  R ≠ 0 ∧ R MHD.p = ε*d₀ ∧ x.1 ∈ Ω ∧ BranchFamily e₀ d₀ i x ∧
  Wave.symbol x.1 n R = waveSpeed • R ∧
  (∀ v : State, Wave.symbol x.1 n v = waveSpeed • v ↔ ∃ t : ℝ, t • R = v) ∧
  1/2 < Wave.Signed.numerator e₀ x W ∧ Wave.Signed.numerator e₀ x W < 3/2 ∧
  Wave.Signed.numerator e₀ x W * (-d) = Wave.Signed.amplitude ε d₀ x * (Wave.length x.2 * Wave.Signed.derivative e₀ d₀ x) ∧
  Wave.Signed.derivative e₀ d₀ x ≠ 0 ∧ angularGradient Y z = x.2 + e₀.speed x • W ∧
  (∀ v, d • P v = Wave.Signed.covector e₀ x v • R) ∧ d • P db = R ∧ P db ≠ 0 ∧
  Tendsto (fun t => (T z-t) • fderiv ℝ u.sol (event t (xc t) z)) (𝓝[<] (T z)) (𝓝 P) ∧
  (IsLocalMin T z → angularGradient Y z = x.2 ∧
    Tendsto (fun t => (T z-t) * fderiv ℝ u.sol (event t (xc t) z) db MHD.p)
      (𝓝[<] (T z)) (𝓝 (-(gamma*x.1 MHD.p)/(Wave.length x.2 * Wave.Signed.derivative e₀ d₀ x))))

theorem BranchCoefficient.pole (h : BranchCoefficient e₀ U₀ d₀ u i M ε T Y z xc Z H) (he : 0 < ε)
    (hd₀ : d₀ ≠ 0) (row₀ : e₀.ℓ = Pressure.row d₀) :
    BranchPole e₀ d₀ u i ε T Y z xc (pressureArgs Z) (H ea).1 (-(H et).2.1.1) := by
  let x := pressureArgs Z
  let d := -(H et).2.1.1
  let R := (H ea).1
  let a := Wave.Signed.amplitude ε d₀ x
  let P := Wave.Signed.residue e₀ d₀ x (angularGradient T z)
  obtain ⟨_,_,_,eq,ne,_,hu,reg,fam,lo,hi,law,genuine,tilt,pole,least⟩ := h
  have amp : a ≠ 0 := Wave.Signed.amplitude_ne he hd₀ hu
  have hp : R MHD.p = ε*d₀ := by
    change (H ea).1 MHD.p = _
    rw [eq,PiLp.smul_apply,smul_eq_mul,Wave.Signed.column_pressure row₀ reg,Wave.Signed.amplitude,
      div_mul_cancel₀ _ (mul_pos gamma_pos hu).ne']
  let n := Wave.unit x.2
  let waveSpeed := Wave.homogeneous e₀ x.1 n
  have eigen : Wave.symbol x.1 n R = waveSpeed • R := by
    have line : Wave.symbol x.1 n (Wave.Signed.physicalColumn e₀ d₀ x) = waveSpeed • Wave.Signed.physicalColumn e₀ d₀ x :=
      fam.2.2.1
    have hR : R = a • Wave.Signed.physicalColumn e₀ d₀ x := eq
    rw [hR,map_smul,line,smul_comm a]
  have unique (v : State) :
      Wave.symbol x.1 n v = waveSpeed • v ↔ ∃ t : ℝ, t • R = v := by
    constructor
    · intro hv
      obtain ⟨t,ht⟩ := fam.2.2.2.1 v hv
      refine ⟨t/a,?_⟩
      rw [show R = a • Wave.Signed.physicalColumn e₀ d₀ x from eq,smul_smul,div_mul_cancel₀ _ amp]
      exact ht
    rintro ⟨t,rfl⟩
    rw [map_smul,eigen,smul_comm t]
  have cancel : d * (-Wave.Signed.numerator e₀ x (angularGradient T z) /
      (Wave.length x.2 * Wave.Signed.derivative e₀ d₀ x)) = a := by
    rw [← mul_div_assoc,div_eq_iff (mul_ne_zero (Wave.length_pos _).ne' genuine)]
    calc
      _ = Wave.Signed.numerator e₀ x (angularGradient T z) * (-d) := by ring
      _ = _ := law
  have rank (v) : d • P v = Wave.Signed.covector e₀ x v • R := by
    change d • (Wave.Signed.covector e₀ x v • ((-Wave.Signed.numerator e₀ x (angularGradient T z) /
      (Wave.length x.2 * Wave.Signed.derivative e₀ d₀ x)) • Wave.Signed.physicalColumn e₀ d₀ x)) = _
    rw [smul_comm d,smul_smul d,cancel,show R = a • Wave.Signed.physicalColumn e₀ d₀ x from eq]
  have get : d • P db = R := by rw [rank,Wave.Signed.covector_db,one_smul]
  have hn : P db ≠ 0 := by
    intro zero
    rw [zero,smul_zero] at get
    exact ne get.symm
  exact ⟨ne,hp,hu,fam,eigen,unique,lo,hi,law,genuine,tilt,rank,get,hn,pole,least⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.BranchCoefficient.pole
