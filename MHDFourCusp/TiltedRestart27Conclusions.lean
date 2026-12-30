import MHDFourCusp.TiltedRestart27Partials
import MHDFourCusp.TiltedRestart27ChartRates
import MHDFourCusp.TiltedMovingFiniteAngles

/-!
# Explicit physical conclusions at an incoming cusp

Each predicate below is a conjunction of assertions about one fixed
development. The pressure identity fixes the scale of every label
derivative. The pole and both similarity profiles are centered on
the same time-dependent physical longitude.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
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
open PressureWord.Top.Joint.Collar (fixedEigen)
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

/-- The pressure identity, the two periods and all coordinate
differentials use the same packed field. Time in W is t-T(z). -/
def ClosedPressureChart (v : Development P₀) (i : Family) (b : Budget) (k M ε : ℝ)
    (T X₀ L : Angles → ℝ) (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q) : Prop :=
  let r := ε^8
  let δ := ε^50/16
  let W := closedStrip (-r) r δ
  (ContDiffOn ℝ 10 Φ W ∧ ContDiffOn ℝ 10 F W ∧ ContDiffOn ℝ 10 G W ∧
      ContDiff ℝ 10 L ∧ (∀ x ∈ slab (-r) r, k ≤ fderiv ℝ (slopeJ G) x (0,1)) ∧
      (∀ y ∈ W, dist (pressureArgs (F y)) (MHD.rest,0) ≤ (1+M)*ε ∧
        ∀ p, fderivWithin ℝ Φ W y p = row ((fixedEigen i).scaled ε) (F y) (shiftRate T y.2.1 p) ∧
          fderivWithin ℝ F W y p = G y (shiftRate T y.2.1 p)) ∧
      (∀ y ∈ openStrip (-r) r δ,
        let p := cartesianImage T Φ y
        |Φ y-X₀ y.2.1| ≤ coreWidth i k b.Δ*ε^6/256 ∧
        p ∈ v.dom ∧ (F y).1 = v.sol p ∧ DifferentiableAt ℝ v.sol p) ∧
      (∀ z, ∀ a ∈ Ioo (-r) r,
        |Φ (0,z,a)-X₀ z| ≤ coreWidth i k b.Δ*ε^6/256 ∧
        Tendsto (fun t => v.sol (event t (Φ (0,z,a)) z))
          (𝓝[<] (T z)) (𝓝 (F (0,z,a)).1))) ∧
  ((∃ C : ℝ, ∀ y ∈ W, ((fixedEigen i).scaled ε).ℓ (F y).1 = y.2.2+C ∧
        (F y).1 MHD.p = (ε*Pressure.slope i)*(y.2.2+C)) ∧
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

def PhysicalTraceAt (v : Development P₀) (i : Family) (b : Budget)
    (k ε A H K t₀ : ℝ) (T : Angles → ℝ) (x : ℝ) (z : Angles) (β : ℝ) (Z : Q) (R : State) : Prop :=
  let e := (fixedEigen i).scaled ε
  let w := coreWidth i k b.Δ*ε^6
  β ∈ Icc (k/6) ((b.B₀+2)/6) ∧
  ‖Z‖ ≤ b.B₀+2 ∧ ‖Z.2.2.1‖ ≤ (b.B₀+1)*ε ∧
  (e.ℓ R = 1 ∧ ε ≤ ‖(fixedEigen i).ℓ‖*‖R‖ ∧ ‖R‖ ≤ H*ε) ∧
  ∀ y, |y-x| ≤ w/64 →
    Tendsto (fun t => v.sol (event t y z)) (𝓝[<] (T z)) (𝓝 (physicalTrace v (T z) z y)) ∧
    (∀ t ∈ Ioo t₀ (T z), ‖v.sol (event t y z)-physicalTrace v (T z) z y‖^3 ≤ K*|t-T z|) ∧
    ‖physicalTrace v (T z) z y - Z.1 -
      ((β^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (y-x)) • R‖ ≤ A*ε*|y-x|^(2/3:ℝ)

def PhysicalGradientAt (u : Development P₀) (i : Family) (b : Budget)
    (k ε l H V t₀ τ x : ℝ) (z : Angles) (xc : ℝ → ℝ) : Prop :=
  let w := coreWidth i k b.Δ*ε^6
  let e := ((fixedEigen i).scaled ε).ℓ
  Tendsto xc (𝓝[<] τ) (𝓝 x) ∧
  ∀ t ∈ Ioo t₀ τ,
    let P := fun y => D db u.sol (event t y z)
    event t (xc t) z ∈ u.dom ∧
    |xc t-x| ≤ V*(τ-t) ∧ |xc t-x| ≤ w/256 ∧
    ∀ y, |y-x| ≤ w/64 →
      let scale := ε*(τ-t)+|y-xc t|^((2:ℝ)/3)
      event t y z ∈ u.dom ∧ e (P y) ≤ e (P (xc t)) ∧
      l*ε/scale ≤ ‖P y‖ ∧ ‖P y‖ ≤ H*ε/scale

def PhysicalFamily (i : Family) (x : PressureRows.Args) : Prop :=
  let r := Wave.physicalColumn i x
  let n := Wave.unit x.2
  let U := x.1
  let c := Wave.homogeneous (fixedEigen i) U n
  let w := c - Wave.velocity n U
  let b := Wave.magnetic n U
  let d := b^2 / rho U
  0 < i.sign * w ∧ 0 < i.branch * (w^2-d) ∧
  Wave.symbol U n r = c • r ∧
  (∀ v : State, Wave.symbol U n v = c • v → ∃ t : ℝ, t • r = v) ∧
  r p = gamma * U p ∧ Wave.velocity n r = w ∧ Wave.magnetic n r = 0 ∧ r S = 0 ∧
  ∀ j, r (mag j) = w^2/(w^2-d)*(U (mag j)-b*n j) ∧
    r (v j) = w*n j + (-(b*w))/(rho U*(w^2-d))*(U (mag j)-b*n j)

def PhysicalCoefficient (u : Development P₀) (i : Family) (M ε : ℝ)
    (T Y : Angles → ℝ) (z : Angles) (xc : ℝ → ℝ) (Z : Q) (H : X →L[ℝ] Q) : Prop :=
  let e := (fixedEigen i).scaled ε
  let x := pressureArgs Z
  let W := angularGradient T z
  let d := -(H et).2.1.1
  Z.2.1.1 = 0 ∧ dist x (MHD.rest,0) ≤ ε^5+M*ε ∧
  (H ea).1 = e.vector x ∧ (H ea).1 = Wave.amplitude ε i x • Wave.physicalColumn i x ∧
  (H ea).1 ≠ 0 ∧
  groupFactor e x W * (-d) = fderiv ℝ e.speed x (e.vector x,0) ∧
  x.1 ∈ Ω ∧ (fixedEigen i).Regular x ∧ PhysicalFamily i x ∧
  1/2 < Wave.numerator i x W ∧ Wave.numerator i x W < 3/2 ∧
  Wave.numerator i x W * (-d) = Wave.amplitude ε i x * (Wave.length x.2 * Wave.derivative i x) ∧
  Wave.derivative i x ≠ 0 ∧
  angularGradient Y z = x.2 + (fixedEigen i).speed x • W ∧
  Tendsto (fun t => (T z-t) • fderiv ℝ u.sol (event t (xc t) z))
    (𝓝[<] (T z)) (𝓝 (Wave.residue i x W)) ∧
  (IsLocalMin T z → angularGradient Y z = x.2 ∧
    Tendsto (fun t => (T z-t) * fderiv ℝ u.sol (event t (xc t) z) db p)
      (𝓝[<] (T z)) (𝓝 (-(gamma*x.1 p)/(Wave.length x.2 * Wave.derivative i x))))

def SimilarityTube (u : Development P₀) (i : Family) (b : Budget) (k ε : ℝ)
    (T : Angles → ℝ) (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q)
    (z : Angles) (a : ℝ) (m xc : ℝ → ℝ) : Prop :=
    let r := ε^8
    let δ := ε^50/16
    let c := tubeLow i k
    let C := tubeHigh i b
    let τ := T z
    let H := G (0,z,a)
    let d₀ := -(H et).2.1.1
    let β := fderiv ℝ (slopeJ G) (z,a) (0,1)/6
    let R := (H ea).1
    let J := fun t v => (F (t-τ,z,v)).2.1.1
    let P := fun t v => Φ (t-τ,z,v)
    let U := fun t v => u.sol (event t (P t v) z)
    let σ := Zoom.scale d₀ τ
    let l := Zoom.label m d₀ τ
    let lo := Tube.lower c
    let hi := Tube.upper c C
    Tendsto m (𝓝[<] τ) (𝓝 a) ∧
    (∀ t ∈ Ioo (τ-δ) τ, |m t| ≤ r/4 ∧
      Tube.Slice (J t) (r/2) c C (ε*(τ-t)) a ∧ Tube.Minimizes (J t) (r/2) (m t) ∧ xc t = P t (m t)) ∧
    J τ a = 0 ∧
    (∀ v ∈ Tube.Labels (r/2), c*(v-a)^2 ≤ J τ v ∧ J τ v ≤ C*(v-a)^2 ∧
        (J τ v = 0 ↔ v = a)) ∧
    (∀ t ∈ Ioo (τ-δ) τ, ∀ v ∈ Tube.Labels (r/2),
      let η := v-m t
      let h := ε*(τ-t)
      HasDerivAt (P t) (J t v) v ∧ 0 < J t v ∧
      lo*η^2+lo*h ≤ J t v ∧ J t v ≤ hi*η^2+hi*h ∧
      lo/3*|η|^3+lo*h*|η| ≤ |P t v-xc t| ∧ |P t v-xc t| ≤ hi/3*|η|^3+hi*h*|η|) ∧
    Tendsto (fun t => J t (m t)/(τ-t)) (𝓝[<] τ) (𝓝 d₀) ∧
    Tendsto (fun t => u.sol (event t (xc t) z)) (𝓝[<] τ) (𝓝 (F (0,z,a)).1) ∧
    ∀ B : ℝ, 0 < B →
    (∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc (-B) B, event t (P t (l t s)) z ∈ u.dom) ∧
    TendstoUniformlyOn (fun t s => J t (l t s)/(σ t)^2)
      (fun s => 1+3*β*s^2) (𝓝[<] τ) (Icc (-B) B) ∧
    TendstoUniformlyOn (fun t s => (P t (l t s)-P t (m t))/(σ t)^3)
      (fun s => s+β*s^3) (𝓝[<] τ) (Icc (-B) B) ∧
    TendstoUniformlyOn (fun t s => (σ t)⁻¹ • (U t (l t s)-U t (m t)))
      (fun s => s • R) (𝓝[<] τ) (Icc (-B) B)

/-- All physical statements for a specified chart, including the field
differential used to evaluate the coefficient and the similarity limits. -/
def IncomingAt (u : Development P₀) (i : Family) (b : Budget)
    (k M ε A H K l H' V t₀ : ℝ) (T Y : Angles → ℝ)
    (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q) (L : Angles → ℝ) : Prop :=
  ClosedPressureChart u i b k M ε T Y L Φ F G ∧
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
       PhysicalTraceAt u i b k ε A H K t₀ T (Y z) z β Z R ∧
       ∃ m xc : ℝ → ℝ,
         PhysicalGradientAt u i b k ε l H' V t₀ (T z) (Y z) z xc ∧
         PhysicalCoefficient u i M ε T Y z xc Z D₀ ∧
         SimilarityTube u i b k ε T Φ F G z a m xc
/-- A conclusion about the original physical field. No chosen
approximating charts, approximating developments or comparison
problems occur in this formula. -/
def Incoming (u : Development P₀) (i : Family) (b : Budget)
    (k M ε A H K l H' V t₀ : ℝ) (T Y : Angles → ℝ) : Prop :=
  ∃ (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q) (L : Angles → ℝ),
  IncomingAt u i b k M ε A H K l H' V t₀ T Y Φ F G L

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
