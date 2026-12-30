import MHDFourCusp.TiltedRestart27Conclusions
import MHDFourCusp.GeneralWaveFamily
import MHDFourCusp.GeneralWaveAngles

/-!
# Incoming pressure chart, signed physical law and similarity on a variable background
-/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)

open scoped ContDiff

open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (slab open_sub_closed)
open PressureWord.Top.Joint.Fiber.Lifted (row)
open PressureWord.Top.Joint (clockFactor fastFactor clockFactor_pos)
open PressureWord.Sobolev (poleMatrix)
open FullAtlas (event)
open CubeTrace (signedRealCubeRoot)
open PressureWord.Top.Joint.Fiber.Lifted (readSpacing)
open PressureWord.Top.Joint.Fiber.Roof (angle_in unique_closed)
open PressureRows (Eigen)
open PressureWord.Top.Joint.Fiber.Wave (physicalColumn groupVelocity homogeneous unit relative alfvenSq symbol)

variable {P₀ : Problem 2 State}

set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

/-- The pressure identity, the two periods and all coordinate
differentials use the same packed field. Time in W is t-T(z). -/
def BranchChart (e₀ : PressureRows.Eigen) (U₀ : State) (d₀ : ℝ) (v : Development P₀) (i : Family) (b : Budget) (k M ε : ℝ)
    (T X₀ L : Angles → ℝ) (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q) : Prop :=
  let r := ε^8
  let δ := ε^50/16
  let W := closedStrip (-r) r δ
  (ContDiffOn ℝ 10 Φ W ∧ ContDiffOn ℝ 10 F W ∧ ContDiffOn ℝ 10 G W ∧
      ContDiff ℝ 10 L ∧ (∀ x ∈ slab (-r) r, k ≤ fderiv ℝ (slopeJ G) x (0,1)) ∧
      (∀ y ∈ W, dist (pressureArgs (F y)) (U₀,0) ≤ (1+M)*ε ∧
        ∀ p, fderivWithin ℝ Φ W y p = row (e₀.scaled ε) (F y) (shiftRate T y.2.1 p) ∧
          fderivWithin ℝ F W y p = G y (shiftRate T y.2.1 p)) ∧
      (∀ y ∈ openStrip (-r) r δ,
        let p := cartesianImage T Φ y
        |Φ y-X₀ y.2.1| ≤ coreWidth i k b.Δ*ε^6/256 ∧
        p ∈ v.dom ∧ (F y).1 = v.sol p ∧ DifferentiableAt ℝ v.sol p) ∧
      (∀ z, ∀ a ∈ Ioo (-r) r,
        |Φ (0,z,a)-X₀ z| ≤ coreWidth i k b.Δ*ε^6/256 ∧
        Tendsto (fun t => v.sol (event t (Φ (0,z,a)) z))
          (𝓝[<] (T z)) (𝓝 (F (0,z,a)).1))) ∧
  ((∃ C : ℝ, ∀ y ∈ W, (e₀.scaled ε).ℓ (F y).1 = y.2.2+C ∧
        (F y).1 MHD.p = (ε*d₀)*(y.2.2+C)) ∧
      (∀ j : Fin 2, Function.Periodic L (Pi.single j (2*Real.pi))) ∧
      ∀ y ∈ W, ∀ j : Fin 2, let y' := (y.1,y.2.1+Pi.single j (2*Real.pi),y.2.2)
        Φ y' = Φ y ∧ F y' = F y ∧ G y' = G y) ∧
  (let J := fun y => (F y).2.1.1
   let J₁ := fun y => (G y ea).2.1.1
   let K := fun y => (F y).2.1.2
   (∀ y ∈ W,
     fderivWithin ℝ Φ W y ea = J y ∧
     fderivWithin ℝ F W y ea = G y ea ∧
     fderivWithin ℝ J W y ea = J₁ y ∧
     fderivWithin ℝ J W y et = (G y et).2.1.1 ∧
     ∀ j, fderivWithin ℝ Φ W y (unshift T y.2.1 (angle_in (Pi.single j 1))) = K y j) ∧
   ∀ z v, v ∈ Ioo (-r) r →
     fderivWithin ℝ J₁ W (0,z,v) ea = fderiv ℝ (slopeJ G) (z,v) (0,1))

def BranchTrace (e₀ : PressureRows.Eigen) (v : Development P₀) (i : Family) (b : Budget)
    (k ε A H K t₀ : ℝ) (T : Angles → ℝ) (x : ℝ) (z : Angles) (β : ℝ) (Z : Q) (R : State) : Prop :=
  let e := e₀.scaled ε
  let w := coreWidth i k b.Δ*ε^6
  β ∈ Icc (k/6) ((b.B₀+2)/6) ∧
  ‖Z‖ ≤ b.B₀+2 ∧ ‖Z.2.2.1‖ ≤ (b.B₀+1)*ε ∧
  (e.ℓ R = 1 ∧ ε ≤ ‖e₀.ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
  ∀ y, |y-x| ≤ w/64 →
    Tendsto (fun t => v.sol (event t y z)) (𝓝[<] (T z)) (𝓝 (physicalTrace v (T z) z y)) ∧
    (∀ t ∈ Ioo t₀ (T z), ‖v.sol (event t y z)-physicalTrace v (T z) z y‖^3 ≤ K*|t-T z|) ∧
    ‖physicalTrace v (T z) z y - Z.1 -
      ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (y-x)) • R‖ ≤ A*ε*|y-x|^(2/3:ℝ)

def BranchGradient (e₀ : PressureRows.Eigen) (u : Development P₀) (i : Family) (b : Budget)
    (k ε l H V t₀ τ x : ℝ) (z : Angles) (xc : ℝ → ℝ) : Prop :=
  let w := coreWidth i k b.Δ*ε^6
  let e := (e₀.scaled ε).ℓ
  Tendsto xc (𝓝[<] τ) (𝓝 x) ∧
  ∀ t ∈ Ioo t₀ τ,
    let P := fun y => D db u.sol (event t y z)
    event t (xc t) z ∈ u.dom ∧
    |xc t-x| ≤ V*(τ-t) ∧ |xc t-x| ≤ w/256 ∧
    ∀ y, |y-x| ≤ w/64 →
      let scale := ε*(τ-t)+|y-xc t|^((2:ℝ)/3)
      event t y z ∈ u.dom ∧ e (P y) ≤ e (P (xc t)) ∧
      l*ε/scale ≤ ‖P y‖ ∧ ‖P y‖ ≤ H*ε/scale

def BranchFamily (e₀ : PressureRows.Eigen) (d₀ : ℝ) (i : Family) (x : PressureRows.Args) : Prop :=
  let r := Wave.Signed.physicalColumn e₀ d₀ x
  let n := Wave.unit x.2
  let U := x.1
  let c := Wave.homogeneous e₀ U n
  let w := c - Wave.velocity n U
  let b := Wave.magnetic n U
  let d := b^2 / rho U
  0 < i.sign * w ∧ 0 < i.branch * (w^2-d) ∧
  Wave.symbol U n r = c • r ∧
  (∀ v : State, Wave.symbol U n v = c • v → ∃ t : ℝ, t • r = v) ∧
  r p = gamma * U p ∧ Wave.velocity n r = w ∧ Wave.magnetic n r = 0 ∧ r S = 0 ∧
  ∀ j, r (mag j) = w^2/(w^2-d)*(U (mag j)-b*n j) ∧
    r (v j) = w*n j + (-(b*w))/(rho U*(w^2-d))*(U (mag j)-b*n j)

def BranchCoefficient (e₀ : PressureRows.Eigen) (U₀ : State) (d₀ : ℝ) (u : Development P₀) (i : Family) (M ε : ℝ)
    (T Y : Angles → ℝ) (z : Angles) (xc : ℝ → ℝ) (Z : Q) (H : X →L[ℝ] Q) : Prop :=
  let e := e₀.scaled ε
  let x := pressureArgs Z
  let W := angularGradient T z
  let d := -(H et).2.1.1
  Z.2.1.1 = 0 ∧ dist x (U₀,0) ≤ ε^5+M*ε ∧
  (H ea).1 = e.vector x ∧ (H ea).1 = Wave.Signed.amplitude ε d₀ x • Wave.Signed.physicalColumn e₀ d₀ x ∧
  (H ea).1 ≠ 0 ∧
  groupFactor e x W * (-d) = fderiv ℝ e.speed x (e.vector x,0) ∧
  x.1 ∈ Ω ∧ e₀.Regular x ∧ BranchFamily e₀ d₀ i x ∧
  1/2 < Wave.Signed.numerator e₀ x W ∧ Wave.Signed.numerator e₀ x W < 3/2 ∧
  Wave.Signed.numerator e₀ x W * (-d) = Wave.Signed.amplitude ε d₀ x * (Wave.length x.2 * Wave.Signed.derivative e₀ d₀ x) ∧
  Wave.Signed.derivative e₀ d₀ x ≠ 0 ∧
  angularGradient Y z = x.2 + e₀.speed x • W ∧
  Tendsto (fun t => (T z-t) • fderiv ℝ u.sol (event t (xc t) z))
    (𝓝[<] (T z)) (𝓝 (Wave.Signed.residue e₀ d₀ x W)) ∧
  (IsLocalMin T z → angularGradient Y z = x.2 ∧
    Tendsto (fun t => (T z-t) * fderiv ℝ u.sol (event t (xc t) z) db p)
      (𝓝[<] (T z)) (𝓝 (-(gamma*x.1 p)/(Wave.length x.2 * Wave.Signed.derivative e₀ d₀ x))))

/-- All physical statements for a specified chart, including the field
differential used to evaluate the coefficient and the similarity limits. -/
def BranchIncomingAt (e₀ : PressureRows.Eigen) (U₀ : State) (d₀ : ℝ) (u : Development P₀) (i : Family) (b : Budget)
    (k M ε A H K l H' V t₀ : ℝ) (T Y : Angles → ℝ)
    (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q) (L : Angles → ℝ) : Prop :=
  BranchChart e₀ U₀ d₀ u i b k M ε T Y L Φ F G ∧
  ∀ z, let a := L z
       let y := (0,z,a)
       let Z := F y
       let D₀ := G y
       let R := (D₀ ea).1
       let rate := -(D₀ et).2.1.1
       let β := fderiv ℝ (slopeJ G) (z,a) (0,1)/6
       |a| ≤ ε^25 ∧ a ∈ Ioo (-(ε^8/2)) (ε^8/2) ∧
       Φ y = Y z ∧ (D₀ ea).2.1.1 = 0 ∧
       clockFactor i*ε ≤ rate ∧ rate ≤ fastFactor i*ε ∧
       0 < rate ∧ 0 < β ∧
       BranchTrace e₀ u i b k ε A H K t₀ T (Y z) z β Z R ∧
       ∃ m xc : ℝ → ℝ,
         BranchGradient e₀ u i b k ε l H' V t₀ (T z) (Y z) z xc ∧
         BranchCoefficient e₀ U₀ d₀ u i M ε T Y z xc Z D₀ ∧
         SimilarityTube u i b k ε T Φ F G z a m xc
/-- A conclusion about the original physical field. No chosen
approximating charts, approximating developments or comparison
problems occur in this formula. -/
def BranchIncoming (e₀ : PressureRows.Eigen) (U₀ : State) (d₀ : ℝ) (u : Development P₀) (i : Family) (b : Budget)
    (k M ε A H K l H' V t₀ : ℝ) (T Y : Angles → ℝ) : Prop :=
  ∃ (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q) (L : Angles → ℝ),
  BranchIncomingAt e₀ U₀ d₀ u i b k M ε A H K l H' V t₀ T Y Φ F G L

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
