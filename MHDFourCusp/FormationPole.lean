import MHDFourCusp.TiltedRestart27Conclusions

/-!
# Reading the rank-one pole from the actual label and time derivatives

The pole on the longitudinal vector is R / d, where R is the state
derivative in the normalized pressure label and d is minus the time
derivative of the spacing. This also fixes its sign and normalization.
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9100
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open FullAtlas (event)
open PressureRows (Args db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family}
    {ε M : ℝ} {T Y : Angles → ℝ} {z : Angles}
    {xc : ℝ → ℝ} {Z : Q} {H : X →L[ℝ] Q}

def PoleAt (u : Development P₀) (i : Family) (ε : ℝ) (T Y : Angles → ℝ)
    (z : Angles) (xc : ℝ → ℝ) (x : Args) (R : State) (d : ℝ) : Prop :=
  let W := angularGradient T z
  let n := Wave.unit x.2
  let waveSpeed := Wave.homogeneous (fixedEigen i) x.1 n
  let P := Wave.residue i x W
  R ≠ 0 ∧ R MHD.p = ε*Pressure.slope i ∧ x.1 ∈ Ω ∧ PhysicalFamily i x ∧
  Wave.symbol x.1 n R = waveSpeed • R ∧
  (∀ v : State, Wave.symbol x.1 n v = waveSpeed • v ↔ ∃ t : ℝ, t • R = v) ∧
  1/2 < Wave.numerator i x W ∧ Wave.numerator i x W < 3/2 ∧
  Wave.numerator i x W * (-d) = Wave.amplitude ε i x * (Wave.length x.2 * Wave.derivative i x) ∧
  Wave.derivative i x ≠ 0 ∧ angularGradient Y z = x.2 + (fixedEigen i).speed x • W ∧
  (∀ v, d • P v = Wave.covector i x v • R) ∧ d • P db = R ∧ P db ≠ 0 ∧
  Tendsto (fun t => (T z-t) • fderiv ℝ u.sol (event t (xc t) z)) (𝓝[<] (T z)) (𝓝 P) ∧
  (IsLocalMin T z → angularGradient Y z = x.2 ∧
    Tendsto (fun t => (T z-t) * fderiv ℝ u.sol (event t (xc t) z) db MHD.p)
      (𝓝[<] (T z)) (𝓝 (-(gamma*x.1 MHD.p)/(Wave.length x.2 * Wave.derivative i x))))

theorem PhysicalCoefficient.pole (h : PhysicalCoefficient u i M ε T Y z xc Z H) (he : 0 < ε) :
    PoleAt u i ε T Y z xc (pressureArgs Z) (H ea).1 (-(H et).2.1.1) := by
  let x := pressureArgs Z
  let d := -(H et).2.1.1
  let R := (H ea).1
  let a := Wave.amplitude ε i x
  let P := Wave.residue i x (angularGradient T z)
  obtain ⟨_,_,_,eq,ne,_,hu,reg,fam,lo,hi,law,genuine,tilt,pole,least⟩ := h
  have amp : a ≠ 0 := Wave.amplitude_ne he i hu
  have hp : R MHD.p = ε*Pressure.slope i := by
    change (H ea).1 MHD.p = _
    rw [eq,PiLp.smul_apply,smul_eq_mul,Wave.column_pressure reg,Wave.amplitude,
      div_mul_cancel₀ _ (mul_pos gamma_pos hu).ne']
  let n := Wave.unit x.2
  let waveSpeed := Wave.homogeneous (fixedEigen i) x.1 n
  have eigen : Wave.symbol x.1 n R = waveSpeed • R := by
    have line : Wave.symbol x.1 n (Wave.physicalColumn i x) = waveSpeed • Wave.physicalColumn i x :=
      fam.2.2.1
    have hR : R = a • Wave.physicalColumn i x := eq
    rw [hR,map_smul,line,smul_comm a]
  have unique (v : State) :
      Wave.symbol x.1 n v = waveSpeed • v ↔ ∃ t : ℝ, t • R = v := by
    constructor
    · intro hv
      obtain ⟨t,ht⟩ := fam.2.2.2.1 v hv
      refine ⟨t/a,?_⟩
      rw [show R = a • Wave.physicalColumn i x from eq,smul_smul,div_mul_cancel₀ _ amp]
      exact ht
    rintro ⟨t,rfl⟩
    rw [map_smul,eigen,smul_comm t]
  have cancel : d * (-Wave.numerator i x (angularGradient T z) /
      (Wave.length x.2 * Wave.derivative i x)) = a := by
    rw [← mul_div_assoc,div_eq_iff (mul_ne_zero (Wave.length_pos _).ne' genuine)]
    calc
      _ = Wave.numerator i x (angularGradient T z) * (-d) := by ring
      _ = _ := law
  have rank (v) : d • P v = Wave.covector i x v • R := by
    change d • (Wave.covector i x v • ((-Wave.numerator i x (angularGradient T z) /
      (Wave.length x.2 * Wave.derivative i x)) • Wave.physicalColumn i x)) = _
    rw [smul_comm d,smul_smul d,cancel,show R = a • Wave.physicalColumn i x from eq]
  have get : d • P db = R := by rw [rank,Wave.covector_db,one_smul]
  have hn : P db ≠ 0 := by
    intro zero
    rw [zero,smul_zero] at get
    exact ne get.symm
  exact ⟨ne,hp,hu,fam,eigen,unique,lo,hi,law,genuine,tilt,rank,get,hn,pole,least⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.PhysicalCoefficient.pole
