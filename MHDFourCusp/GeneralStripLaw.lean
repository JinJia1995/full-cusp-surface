import MHDFourCusp.TiltedRestart27PressureLaw
import MHDFourCusp.GeneralPencilEnd
import MHDFourCusp.GeneralWaveCoefficient
import MHDFourCusp.GeneralWaveRange
import MHDFourCusp.GeneralPencilBounds

/-!
# Identify the exact spectral branch, speed derivative and pressure residue together
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Fiber (BranchBounds)
open scoped ContDiff

open PressureRows (Args Eigen)
open PressureWord.Top.Joint.Fiber (pressureArgs groupFactor angularGradient)
open PressureWord.Top.Joint.Fiber.Lifted (readArgs row)
open PressureWord.Top.Joint.Fiber

open PressureWord.Sobolev (poleMatrix)

set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

theorem pressure_limit_at (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ →
    ∀ {d₀ : ℝ}, d₀ ≠ 0 → Wave.Signed.Oriented i e₀ U₀ M ε →
    ∀ {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c A : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ : ℝ} {T : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c j) k (A j) (l j) (u j) ∧ (q j).e = e₀.scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (U₀,0) ≤ M*ε)) →
      ∀ (z : Angles) (Z : Q) (H : X →L[ℝ] Q),
      Tendsto (fun j => (h j).terminalState z) along (𝓝 Z) →
      Tendsto (fun j => (h j).dStar z) along (𝓝 (-(H et).2.1.1)) →
      Tendsto (fun j => (h j).FStar z) along (𝓝 (H ea).1) →
      Tendsto (fun j => angularGradient (S j) z) along (𝓝 (angularGradient T z)) →
      ‖angularGradient T z‖ ≤ ε → 0 < -(H et).2.1.1 →
      let e := e₀.scaled ε
      let x := pressureArgs Z
      let W := angularGradient T z
      let d := -(H et).2.1.1
      Z.2.1.1 = 0 ∧ dist x (U₀,0) ≤ ε^5+M*ε ∧
      (H ea).1 = e.vector x ∧ (H ea).1 = Wave.Signed.amplitude ε d₀ x • Wave.Signed.physicalColumn e₀ d₀ x ∧
      groupFactor e x W * (-d) = fderiv ℝ e.speed x (e.vector x,0) ∧
      x.1 ∈ Ω ∧ e₀.Regular x ∧
      LinearMap.ker (e₀.M x).toLinearMap =
        Submodule.span ℝ ({e₀.vector x} : Set State) ∧
      0 < i.sign * Wave.relative e₀ x ∧
      0 < i.branch * ((Wave.relative e₀ x)^2-Wave.alfvenSq (Wave.unit x.2) x.1) ∧
      1/2 < Wave.Signed.numerator e₀ x W ∧ Wave.Signed.numerator e₀ x W < 3/2 ∧
      Wave.Signed.numerator e₀ x W * (-d) =
        Wave.Signed.amplitude ε d₀ x * (Wave.length x.2 * Wave.Signed.derivative e₀ d₀ x) ∧
      Wave.Signed.derivative e₀ d₀ x ≠ 0 ∧
      poleMatrix (q 0) Z (H et) = Wave.Signed.residue e₀ d₀ x W := by
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ε^5+M*ε < R₀ :=
    (show ContinuousAt (fun e : ℝ => e^5+M*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hR₀)
  filter_upwards [terminal_equation b i hk,b.end_range i M,
    small.filter_mono nhdsWithin_le_nhds] with ε eq endpt tiny e₀ U₀ branch d₀ hd₀ near
  intro ξ u q l v ρ κ c A S Y t₀ T h start src z Z H lf lm lv la cost fall e x W d
  have bounds (j) : ((h j).terminalState z).2.1.1 = 0 ∧
      dist (pressureArgs ((h j).terminalState z)) (U₀,0) ≤ ε^5+M*ε := by
    obtain ⟨_,_,_,_,_,data,_,init⟩ := src j
    exact endpt (h j) start data init z
  have zero : Z.2.1.1 = 0 := tendsto_nhds_unique lf.snd_nhds.fst_nhds.fst_nhds
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (bounds j).1.symm))
  have arg : Tendsto (fun j => pressureArgs ((h j).terminalState z)) along (𝓝 x) :=
    readArgs.continuous.continuousAt.tendsto.comp lf
  have close : dist x (U₀,0) ≤ ε^5+M*ε :=
    le_of_tendsto (arg.dist (tendsto_const_nhds (x := (U₀,0))))
      (Eventually.of_forall fun j => (bounds j).2)
  have laws (j) : let x' := pressureArgs ((h j).terminalState z)
                  (h j).FStar z = e.vector x' ∧
                  groupFactor e x' (angularGradient (S j) z) * (-(h j).dStar z) =
                    fderiv ℝ e.speed x' (e.vector x',0) := by
    obtain ⟨rad,left,right,lo,up,data,row,_⟩ := src j
    have law := eq (h j) start rad left right lo up data z
    rw [row] at law
    exact law
  obtain ⟨safe,speed,vector,reg,simple⟩ := branch.spectral x (close.trans tiny.le)
  obtain ⟨identified,law⟩ := transfer_law (e := e) speed (vector.const_smul ε)
    lf lm la lv (fun j => (laws j).1) (fun j => (laws j).2)
  obtain ⟨sgn,gap,lo,up⟩ := near x W close cost
  have row : (q 0).e = e := (src 0).2.2.2.2.2.2.1
  have den : groupFactor (q 0).e x W = Wave.Signed.numerator e₀ x W := by
    rw [row]
    exact Wave.group_factor reg.speed W
  have low : 1/2 < Wave.Signed.numerator e₀ x W := by rw [← den,row]; exact lo
  have high : Wave.Signed.numerator e₀ x W < 3/2 := by rw [← den,row]; exact up
  have pos : 0 < groupFactor (q 0).e x W :=
    den.symm ▸ (lt_trans (by norm_num : (0:ℝ) < 1/2) low)
  have trueLaw : groupFactor (q 0).e x W * (H et).2.1.1 =
      fderiv ℝ (q 0).e.speed x ((q 0).e.vector x,0) := by
    rw [row]
    rw [neg_neg] at law
    exact law
  obtain ⟨_,formula,nonzero,pole⟩ :=
    Wave.Signed.physical_coefficient (e₀ := e₀) (ε := ε) (z := Z) (v₀ := H et) (q := q 0)
      hd₀ row safe reg pos (neg_pos.mp fall) trueLaw
  refine ⟨zero,close,identified,identified.trans (Wave.Signed.scaled_column ε e₀ hd₀ safe),
    law,safe,reg,simple,sgn,gap,low,high,?_,nonzero,pole⟩
  rw [show -d = (H et).2.1.1 from neg_neg _]
  exact formula

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.pressure_limit_at
