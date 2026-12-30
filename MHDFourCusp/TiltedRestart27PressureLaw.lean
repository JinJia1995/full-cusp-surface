import MHDFourCusp.TiltedRestart27ClockAxes
import MHDFourCusp.TiltedMovingParameters
import MHDFourCusp.TiltedMovingPoleLaw
import MHDFourCusp.TiltedMovingAngular

/-!
# The physical characteristic law on a limiting pressure sheet

The time component is the limit of the actual time word in each
tilted pencil. The normal component is the limit of the first
pressure derivative on the very same sheet. Both ε factors are
kept until the physical residue has been computed.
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
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open PressureRows (Args Eigen)
open PressureWord.Top.Joint.Fiber (pressureArgs groupFactor angularGradient)
open PressureWord.Top.Joint.Fiber.Lifted (readArgs row)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Collar (common_spectrum)
open PressureWord.Sobolev (poleMatrix)

theorem transfer_law {e : Eigen} {Z : ℕ → Q} {m : ℕ → ℝ} {a : ℕ → Angles}
    {v : ℕ → State} {z : Q} {d : ℝ} {A : Angles} {V : State}
    (reg : ContDiffAt ℝ ∞ e.speed (pressureArgs z))
    (smooth : ContDiffAt ℝ ∞ e.vector (pressureArgs z))
    (lf : Tendsto Z along (𝓝 z))
    (lm : Tendsto m along (𝓝 d)) (la : Tendsto a along (𝓝 A)) (lv : Tendsto v along (𝓝 V))
    (vector : ∀ j, v j = e.vector (pressureArgs (Z j)))
    (laws : ∀ j, groupFactor e (pressureArgs (Z j)) (a j) * (-m j) =
      fderiv ℝ e.speed (pressureArgs (Z j)) (e.vector (pressureArgs (Z j)),0)) :
    V = e.vector (pressureArgs z) ∧
    groupFactor e (pressureArgs z) A * (-d) =
      fderiv ℝ e.speed (pressureArgs z) (e.vector (pressureArgs z),0) := by
  have lp : Tendsto (fun j => pressureArgs (Z j)) along (𝓝 (pressureArgs z)) :=
    readArgs.continuous.continuousAt.tendsto.comp lf
  have D := (reg.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp lp
  have L : Tendsto (fun j => e.vector (pressureArgs (Z j))) along (𝓝 (e.vector (pressureArgs z))) :=
    smooth.continuousAt.tendsto.comp lp
  have rate := ((apply_limit D (tendsto_const_nhds (x := (0:State)) |>.prodMk_nhds la)).const_add
    1).mul lm.neg
  have wave := apply_limit D (L.prodMk_nhds (tendsto_const_nhds (x := (0:Angles))))
  exact ⟨tendsto_nhds_unique (lv.congr' (Eventually.of_forall vector)) L,
    tendsto_nhds_unique (rate.congr' (Eventually.of_forall laws)) wave⟩

theorem terminal_equation (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {l h : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (p : CenteredPencil u q₀ t₀ i ε κ b l h T Y),
      0 < t₀ → 0 < r → l 0 = -r → h 0 = r →
      (∀ j : Fin 2, l j.succ = 0) → (∀ j : Fin 2, h j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A l h →
      ∀ z, let x := pressureArgs (p.terminalState z)
           p.FStar z = q₀.e.vector x ∧
           groupFactor q₀.e x (angularGradient T z) * (-p.dStar z) =
             fderiv ℝ q₀.e.speed x (q₀.e.vector x,0) := by
  obtain ⟨C,_,price⟩ := b.field_bounds i
  filter_upwards [b.terminal_identity i hk,b.identify i hk,price] with ε id normal cost
  intro ξ u q₀ l h t₀ κ r c A T Y p started hr left right lo up src z x
  refine ⟨(normal p started hr left right lo up src z).2,?_⟩
  let d := p.trial z
  let y := p.center z
  have pay := cost p started hr left right lo up
  have dyn := (p.sheet z).dynamics
  rw [p.chart,p.map,p.time] at dyn
  obtain ⟨X,Z,R,D,v,tr,_,diff,_⟩ := dyn
  have stamp := p.field_time started (fun u hu => (pay u hu).1)
    (fun u hu j hj => (pay u hu).2 j (hj.trans (by decide))) z diff
  have eq : pressureArgs (Z y) = x :=
    congrArg pressureArgs (p.terminal_matches started z (p.phase z) tr).2.1.symm
  have clock : -p.dStar z = (v y).2.1.1 := by
    rw [CenteredPencil.dStar,stamp,neg_neg]
  have law := id p started hr left right lo up src z tr diff
  rw [eq,d.row] at law
  rw [clock]
  exact law

theorem pressure_limit (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c A : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ : ℝ} {T : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c j) k (A j) (l j) (u j) ∧ (q j).e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε)) →
      ∀ (z : Angles) (Z : Q) (H : X →L[ℝ] Q),
      Tendsto (fun j => (h j).terminalState z) along (𝓝 Z) →
      Tendsto (fun j => (h j).dStar z) along (𝓝 (-(H et).2.1.1)) →
      Tendsto (fun j => (h j).FStar z) along (𝓝 (H ea).1) →
      Tendsto (fun j => angularGradient (S j) z) along (𝓝 (angularGradient T z)) →
      ‖angularGradient T z‖ ≤ ε → 0 < -(H et).2.1.1 →
      let e := (fixedEigen i).scaled ε
      let x := pressureArgs Z
      let W := angularGradient T z
      let d := -(H et).2.1.1
      Z.2.1.1 = 0 ∧ dist x (MHD.rest,0) ≤ ε^5+M*ε ∧
      (H ea).1 = e.vector x ∧ (H ea).1 = Wave.amplitude ε i x • Wave.physicalColumn i x ∧
      groupFactor e x W * (-d) = fderiv ℝ e.speed x (e.vector x,0) ∧
      x.1 ∈ Ω ∧ (fixedEigen i).Regular x ∧
      LinearMap.ker ((fixedEigen i).M x).toLinearMap =
        Submodule.span ℝ ({(fixedEigen i).vector x} : Set State) ∧
      0 < i.sign * Wave.relative (fixedEigen i) x ∧
      0 < i.branch * ((Wave.relative (fixedEigen i) x)^2-Wave.alfvenSq (Wave.unit x.2) x.1) ∧
      1/2 < Wave.numerator i x W ∧ Wave.numerator i x W < 3/2 ∧
      Wave.numerator i x W * (-d) =
        Wave.amplitude ε i x * (Wave.length x.2 * Wave.derivative i x) ∧
      Wave.derivative i x ≠ 0 ∧
      poleMatrix (q 0) Z (H et) = Wave.residue i x W := by
  obtain ⟨R,B,s⟩ := common_spectrum
  have small : ∀ᶠ ε : ℝ in 𝓝 0, ε^5+M*ε < R :=
    (show ContinuousAt (fun e : ℝ => e^5+M*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using s.pos)
  filter_upwards [terminal_equation b i hk,b.end_arguments i M,Wave.nearby i M,
    small.filter_mono nhdsWithin_le_nhds] with ε eq endpt near tiny
  intro ξ u q l v ρ κ c A S Y t₀ T h start src z Z H lf lm lv la cost fall e x W d
  have bounds (j) : ((h j).terminalState z).2.1.1 = 0 ∧
      dist (pressureArgs ((h j).terminalState z)) (MHD.rest,0) ≤ ε^5+M*ε := by
    obtain ⟨_,_,_,_,_,data,_,init⟩ := src j
    exact endpt (h j) start data init z
  have zero : Z.2.1.1 = 0 := tendsto_nhds_unique lf.snd_nhds.fst_nhds.fst_nhds
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (bounds j).1.symm))
  have arg : Tendsto (fun j => pressureArgs ((h j).terminalState z)) along (𝓝 x) :=
    readArgs.continuous.continuousAt.tendsto.comp lf
  have close : dist x (MHD.rest,0) ≤ ε^5+M*ε :=
    le_of_tendsto (arg.dist (tendsto_const_nhds (x := (MHD.rest,0))))
      (Eventually.of_forall fun j => (bounds j).2)
  have laws (j) : let x' := pressureArgs ((h j).terminalState z)
                  (h j).FStar z = e.vector x' ∧
                  groupFactor e x' (angularGradient (S j) z) * (-(h j).dStar z) =
                    fderiv ℝ e.speed x' (e.vector x',0) := by
    obtain ⟨rad,left,right,lo,up,data,row,_⟩ := src j
    have law := eq (h j) start rad left right lo up data z
    rw [row] at law
    exact law
  obtain ⟨_,speed,vector⟩ := s.spec i x
    (s.contains (Metric.mem_closedBall.mpr (close.trans tiny.le)))
  obtain ⟨identified,law⟩ := transfer_law (e := e) speed (vector.const_smul ε)
    lf lm la lv (fun j => (laws j).1) (fun j => (laws j).2)
  obtain ⟨safe,reg,simple,sgn,gap,lo,up⟩ := near x W close cost
  have row : (q 0).e = e := (src 0).2.2.2.2.2.2.1
  have den : groupFactor (q 0).e x W = Wave.numerator i x W := by
    rw [row]
    exact Wave.group_factor reg.speed W
  have low : 1/2 < Wave.numerator i x W := by rw [← den,row]; exact lo
  have high : Wave.numerator i x W < 3/2 := by rw [← den,row]; exact up
  have pos : 0 < groupFactor (q 0).e x W :=
    den.symm ▸ (lt_trans (by norm_num : (0:ℝ) < 1/2) low)
  have trueLaw : groupFactor (q 0).e x W * (H et).2.1.1 =
      fderiv ℝ (q 0).e.speed x ((q 0).e.vector x,0) := by
    rw [row]
    rw [neg_neg] at law
    exact law
  obtain ⟨_,formula,nonzero,pole⟩ :=
    Wave.physical_coefficient (i := i) (ε := ε) (z := Z) (v₀ := H et) (q := q 0)
      row safe reg pos (neg_pos.mp fall) trueLaw
  refine ⟨zero,close,identified,identified.trans (Wave.scaled_column ε i safe),
    law,safe,reg,simple,sgn,gap,low,high,?_,nonzero,pole⟩
  rw [show -d = (H et).2.1.1 from neg_neg _]
  exact formula

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.transfer_law
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.terminal_equation
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.pressure_limit
