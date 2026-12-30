import MHDFourCusp.TiltedRestart27Label
import MHDFourCusp.TiltedRestart27ClockMap
import MHDFourCusp.TiltedRestart27PhysicalMap
import MHDFourCusp.TiltedRestart27PhysicalAxes
import MHDFourCusp.TiltedRestart27TubeMap

/-!
# The incoming coordinate strip on the same physical development

The differential and the pointwise reads are established on a
single strip, with all top values interpreted as left traces.
-/
set_option autoImplicit false
set_option maxHeartbeats 9700000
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

theorem strip_reconstruct (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {P₀ : Problem 2 State} {v : Development P₀}
      {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c A : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ τ x : ℝ} {T X₀ : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c j) k (A j) (l j) (u j) ∧ (q j).e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε)) →
      (∀ j z n, n ≤ 11 →
        ‖iteratedFDeriv ℝ n (fun y => t₀+S j y-τ) z‖ ≤ ε^16 ∧
        ‖iteratedFDeriv ℝ n (fun y => label (Y j y)-x) z‖ ≤ ε^16) →
      (∀ j, ContDiff ℝ 11 (fun z => t₀+S j z)) →
      (∀ z, t₀+ε^50/2 ≤ T z) →
      (∀ z, Tendsto (fun j => t₀+S j z) along (𝓝 (T z))) →
      (∀ z, Tendsto (fun j => label (Y j z)) along (𝓝 (X₀ z))) →
      (∀ z, ∀ y, |y-X₀ z| ≤ coreWidth i k b.Δ*ε^6/64 → ∀ t ∈ Ioo t₀ (T z),
        let p := event t y z
        p ∈ v.dom ∧ DifferentiableAt ℝ v.sol p ∧
        Tendsto (fun j => (d j).sol p) along (𝓝 (v.sol p)) ∧
        Tendsto (fun j => fderiv ℝ (d j).sol p) along (𝓝 (fderiv ℝ v.sol p))) →
      let r := ε^8
      let δ := ε^50/16
      let W := closedStrip (-r) r δ
      let φ := fun j => attach (S j) (h j).position
      let f := fun j => attach (S j) (h j).field
      let g := fun j => attach (S j) (fderiv ℝ (h j).field)
      let a := fun j => (h j).label
      let Φ := value φ
      let F := value f
      let G := value g
      let L := value a
      ContDiffOn ℝ 10 Φ W ∧ ContDiffOn ℝ 10 F W ∧ ContDiffOn ℝ 10 G W ∧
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
          (𝓝[<] (T z)) (𝓝 (F (0,z,a)).1)) ∧
      (∀ y ∈ W, ∀ v : ℕ → X, Tendsto v along (𝓝[W] y) →
        Tendsto (fun j => φ j (v j)) along (𝓝 (Φ y)) ∧
        Tendsto (fun j => f j (v j)) along (𝓝 (F y)) ∧
        Tendsto (fun j => g j (v j)) along (𝓝 (G y)) ∧
        ∀ n ≤ 10,
          Tendsto (fun j => iteratedFDerivWithin ℝ n (φ j) W (v j))
            along (𝓝 (iteratedFDerivWithin ℝ n Φ W y)) ∧
          Tendsto (fun j => iteratedFDerivWithin ℝ n (f j) W (v j))
            along (𝓝 (iteratedFDerivWithin ℝ n F W y)) ∧
          Tendsto (fun j => iteratedFDerivWithin ℝ n (g j) W (v j))
            along (𝓝 (iteratedFDerivWithin ℝ n G W y))) ∧
      ∀ z, let y := (0,z,L z)
           let H := G y
           let d₀ := -(H et).2.1.1
           let β := fderiv ℝ (slopeJ G) (z,L z) (0,1)/6
           |L z| ≤ ε^25 ∧ L z ∈ Ioo (-(r/2)) (r/2) ∧
           Φ y = X₀ z ∧ (H ea).2.1.1 = 0 ∧
           clockFactor i*ε ≤ d₀ ∧ d₀ ≤ fastFactor i*ε ∧
           Tendsto (fun j => (h j).label z) along (𝓝 (L z)) ∧
           Tendsto (fun j => (h j).betaStar z) along (𝓝 β) ∧
           Tendsto (fun j => (h j).dStar z) along (𝓝 d₀) ∧
           Tendsto (fun j => (h j).terminalState z) along (𝓝 (F y)) ∧
           Tendsto (fun j => (h j).FStar z) along (𝓝 (H ea).1) ∧
           Tendsto (fun j => angularGradient (S j) z) along (𝓝 (angularGradient T z)) ∧
           ‖angularGradient T z‖ ≤ ε := by
  filter_upwards [strip_label b i hk M,strip_axes b i k M,strip_physical b i hk M,
    inner_radius (tubeLow_pos i hk) (tubeHigh_pos i b) b.hΔ,Ioo_mem_nhdsGT zero_lt_one]
    with ε closed axes read price he
  intro P₀ v ξ d q l u ρ κ c A S Y t₀ τ x T X₀ h start src fee reg time clocks location data
  intro r δ W φ f g a Φ F G L
  obtain ⟨C,_,make⟩ := closed
  obtain ⟨⟨ready,sx,sf,sg,moving,mark⟩,sl,bend,station⟩ :=
    make (T := T) (X₀ := X₀) (τ := τ) (x := x) (ρ := ρ) (c := c) (A := A)
      h start src fee (time 0) clocks location
  have fixed (y) (hy : y ∈ W) := moving y hy (fun _ => y)
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds,Eventually.of_forall fun _ => hy⟩)
  have clock := time_derivative (T := T) (τ := τ) (t₀ := t₀) (S := S)
    (Ioo_subset_Ioc_self he) reg (fun j z n hn => (fee j z n hn).1) clocks
  have chain := axes (T := T) (ρ := ρ) (c := c) (A := A) h start src
    (fun z => (clock z).1) (ready.mono fun _ hj => hj.1) sx sf sg (by
      intro y hy
      obtain ⟨_,fl,gl,lim⟩ := fixed y hy
      have stay : ∀ᶠ _ : ℕ in along, y ∈ W := Eventually.of_forall fun _ => hy
      have once := lim 1 (by decide)
      exact ⟨fl,gl,within_first (v := fun _ => y) hy stay once.1,
        within_first (v := fun _ => y) hy stay once.2.1⟩)
  have physical := read (v := v) (T := T) (X₀ := X₀) (ρ := ρ) (c := c) (A := A)
    h start src time clocks location sx.continuousOn sf.continuousOn
    (fun y hy => ⟨(fixed y hy).1,(fixed y hy).2.1⟩)
    (fun z x hx t ht => (data z x hx t ht).2.2.1)
  refine ⟨sx,sf,sg,sl,bend,chain,?_,fun z a ha => (physical z a ha).2,moving,?_⟩
  · rintro ⟨e,z,v'⟩ he' p
    obtain ⟨near,fact⟩ := (physical z v' he'.2).1 e he'.1
    have lt : T z+e ∈ Ioo t₀ (T z) := by
      have lo : -(ε^50/16) < e := he'.1.1
      exact ⟨by linarith only [lo,time z,pow_pos he.1 50],add_lt_of_neg_right _ he'.1.2⟩
    have width : 0 < coreWidth i k b.Δ*ε^6 := mul_pos (coreWidth_pos i hk b.hΔ) (pow_pos he.1 6)
    have pay := data z _ (near.trans (by linarith only [width])) _ lt
    exact ⟨near,pay.1,fact,pay.2.1⟩
  intro z y H d₀ β
  obtain ⟨tiny,inStrip,path,top,lf⟩ := mark z
  obtain ⟨critical,beta,rate,lo,up⟩ := station z
  have hr : 0 < r := pow_pos he.1 8
  have short : L z ∈ Ioo (-(r/2)) (r/2) :=
    abs_lt.mp ((tiny.trans price.2.2.1).trans_lt (by change r/8 < r/2; linarith only [hr]))
  have hδ : 0 < δ := div_pos (pow_pos he.1 50) (by norm_num)
  have edge : y ∈ W := ⟨⟨neg_lt_zero.mpr hδ,le_rfl⟩,inStrip⟩
  have labelLim := (path.mono_right nhdsWithin_le_nhds).snd_nhds.snd_nhds
  refine ⟨tiny,short,top,critical,lo,up,labelLim,beta,rate,lf,?_,(clock z).2⟩
  have lim := (moving y edge _ path).2.2.1
  refine (lim.eval_const ea).fst_nhds.congr' (Eventually.of_forall fun j => ?_)
  change (attach (S j) (fderiv ℝ (h j).field) (0,z,a j z) ea).1 = _
  rw [attach,if_neg (lt_irrefl _)]
  rfl

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.strip_reconstruct
