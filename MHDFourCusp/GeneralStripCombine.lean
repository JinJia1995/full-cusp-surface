import MHDFourCusp.TiltedRestart27Combine
import MHDFourCusp.GeneralStripConclusions
import MHDFourCusp.GeneralStripTube
import MHDFourCusp.GeneralStripProfile
import MHDFourCusp.GeneralStripGradient
import MHDFourCusp.GeneralStripReconstruct
import MHDFourCusp.GeneralStripTorus
import MHDFourCusp.GeneralStripLaw

/-!
# One limiting chart for the physical trace, gradient, exact coefficient and similarity limits
-/
set_option autoImplicit false
set_option maxHeartbeats 820000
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
open PressureWord.Top.Joint.Fiber (BranchBounds)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (slab open_sub_closed)
open PressureWord.Top.Joint.Fiber.Lifted (row)
open PressureWord.Top.Joint (clockFactor fastFactor clockFactor_pos)
open PressureWord.Sobolev (poleMatrix)
open FullAtlas (event)
open CubeTrace (signedRealCubeRoot)
open Regional RegularCost

set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

theorem incoming_given_at (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∃ A H K L₀ H' V : ℝ, 0 < A ∧ 0 < H ∧ 0 < K ∧ 0 < L₀ ∧ 0 < H' ∧ 0 < V ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ →
    ∀ {d₀ : ℝ}, d₀ ≠ 0 → e₀.ℓ = Pressure.row d₀ → Wave.Signed.Oriented i e₀ U₀ M ε →
    ∀ {P₀ : Problem 2 State} {v : Development P₀}
      {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c' A' : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ τ x : ℝ} {T X₀ : Angles → ℝ}
      (charts : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c' j) k (A' j) (l j) (u j) ∧ (q j).e = e₀.scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (U₀,0) ≤ M*ε)) →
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
      ContDiff ℝ 10 T →
      ∃ Φ F L, BranchIncomingAt e₀ U₀ d₀ v i b k M ε A H K L₀ H' V t₀ T X₀ Φ F
        (value (fun j => attach (S j) (fderiv ℝ (charts j).field))) L := by
  obtain ⟨A,H,K,hA,hH,hK,signed⟩ := signed_profile_limit_at b i hk M hR₀ hH₀
  obtain ⟨L₀,H',V,hL₀,hH',hV,grad⟩ := gradient_given_at b i hk M hR₀ hH₀
  refine ⟨A,H,K,L₀,H',V,hA,hH,hK,hL₀,hH',hV,?_⟩
  filter_upwards [signed,grad,strip_reconstruct_at b i hk M hR₀ hH₀,pressure_limit_at b i hk M (H₀ := H₀) hR₀,
    strip_tube_at b i hk M hR₀ hH₀,limit_periods_at b i hk M,row_continuous_at M (H := H₀) hR₀,self_mem_nhdsWithin]
    with ε trace pressure recover law tube turn rowOK he e₀ U₀ branch d₀ hd₀ norm₀ oriented
  have scaled₀ : (e₀.scaled ε).ℓ = Pressure.row (ε*d₀) := by
    change ε⁻¹ • e₀.ℓ = _
    rw [norm₀,Pressure.row,Pressure.row,mul_inv,smul_smul]
  change 0 < ε at he
  intro P₀ v ξ d q l u ρ κ c' A' S Y t₀ τ x T X₀ h start src fee reg time clocks location data st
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
  have hδ : 0 < δ := div_pos (pow_pos he 50) (by norm_num)
  have hr : 0 < r := pow_pos he 8
  have hw : 0 < coreWidth i k b.Δ*ε^6 := mul_pos (coreWidth_pos i hk b.hΔ) (pow_pos he 6)
  have late (z) : t₀ < T z :=
    (lt_add_of_pos_right _ (div_pos (pow_pos he 50) (by norm_num : (0:ℝ)<2))).trans_le (time z)
  obtain ⟨sx,sf,sg,sl,bend,axis,read,upper,moving,marks⟩ :=
    recover branch (T := T) (X₀ := X₀) (x := x) (τ := τ) (A := A') (ρ := ρ) (c := c') (v := v)
      h start src fee reg time clocks location data
  have torus := turn (U₀ := U₀) hd₀ scaled₀ (T := T) (A := A') (ρ := ρ) (c := c') h start src (time 0) (clocks 0) (by
    intro y hy
    have e := moving y hy (fun _ => y) (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds,Eventually.of_forall fun _ => hy⟩)
    exact ⟨e.1,e.2.1,e.2.2.1⟩)
  have der (y) (hy : y ∈ W) := (axis y hy).2
  refine ⟨Φ,F,L,⟨⟨sx,sf,sg,sl,bend,axis,read,upper⟩,torus,
    chart_partials (T := T) (e := e₀.scaled ε) (Φ := Φ) hδ sf sg der⟩,?_⟩
  have inside (z) : L z ∈ Ioo (-r) r := half_radius hr
    (Ioo_subset_Icc_self (marks z).2.1)
  have positive (z) : 0 < -(G (0,z,L z) et).2.1.1 :=
    (mul_pos (clockFactor_pos i) he).trans_le (marks z).2.2.2.2.1
  have point (z) := law branch hd₀ oriented (T := T) (A := A') (ρ := ρ) (c := c') h start src z
    (F (0,z,L z)) (G (0,z,L z)) (marks z).2.2.2.2.2.2.2.2.2.1
    (marks z).2.2.2.2.2.2.2.2.1 (marks z).2.2.2.2.2.2.2.2.2.2.1
    (marks z).2.2.2.2.2.2.2.2.2.2.2.1 (marks z).2.2.2.2.2.2.2.2.2.2.2.2 (positive z)
  have angle := Wave.Signed.top_gradient (e₀ := e₀) (ε := ε) (T := T) (Y := X₀) (F := F)
    hδ inside sx sl (fun y hy p => (der y hy p).1)
    (fun z => (point z).1) (fun z => (marks z).2.2.1.symm)
  intro z a₀ y Z D₀ R rate β
  obtain ⟨small,radius,top,station,lo,hi,_,bx,_,state,ray,_,_⟩ := marks z
  obtain ⟨zero,close,dir,scaled,relation,safe,regular,simple,sign,gap,numL,numH,den,nonzero,res⟩ :=
    point z
  obtain ⟨βrange,norm,residual,column,all⟩ :=
    trace branch (T := T) (v := v) (ρ := ρ) (c := c') (A₀ := A') h start src z (X₀ z) β Z R
      (late z) (clocks z) (location z) bx state ray
      (fun x hx t ht => (data z x hx t ht).2.2.1)
  have posβ : 0 < β := (div_pos hk (by norm_num : (0:ℝ)<6)).trans_le βrange.1
  refine ⟨small,radius,top,station,lo,hi,positive z,posβ,⟨βrange,norm,residual,column,
    fun v hv => (all v hv).2⟩,?_⟩
  obtain ⟨N,minimal,limit,live⟩ :=
    pressure branch (v := v) (a := T z) (x := X₀ z) (z := z) (ρ := ρ) (c' := c') (A := A')
      h start (late z) src (clocks z) (location z)
      (fun t ht x hx => (data z x hx t ht).2.2.2)
  let m := value N
  let xc := value (fun j t => (h j).longitudeAt z t (N j t))
  have gradient : BranchGradient e₀ v i b k ε L₀ H' V t₀ (T z) (X₀ z) z xc := by
    refine ⟨limit,?_⟩
    intro t ht
    obtain ⟨_,_,near,local',hold⟩ := live t ht
    exact ⟨(data z _ (local'.trans (by linarith only [hw])) t ht).1,near,local',
      fun y hy => ⟨(data z y hy t ht).1,hold y hy⟩⟩
  obtain ⟨toMark,slices⟩ := tube branch (T := T) (A := A') (ρ := ρ) (c := c') h start src
    time clocks sf.continuousOn (fun x hx p hp => ⟨(moving x hx p hp).1,(moving x hx p hp).2.1⟩)
    (fun w => ⟨(marks w).1,(marks w).2.2.2.2.2.2.1⟩) z N minimal
  have row₀ : (q 0).e = e₀.scaled ε := (src 0).2.2.2.2.2.2.1
  have derivatives (w) (hw : w ∈ W) (p) :
      fderivWithin ℝ Φ W w p = row (q 0).e (F w) (shiftRate T w.2.1 p) ∧
      fderivWithin ℝ F W w p = G w (shiftRate T w.2.1 p) := by
    rw [row₀]
    exact der w hw p
  have cont : ContinuousAt (row (q 0).e) Z := by
    rw [row₀]
    exact rowOK branch Z (axis y ⟨⟨neg_lt_zero.mpr hδ,le_rfl⟩,inside z⟩).1
  have vec : R = (q 0).e.vector (pressureArgs Z) := by rw [row₀]; exact dir
  obtain ⟨hit,interval,prices,speed,stateLimit,matrix,zoom⟩ :=
    chart_rates (q := q 0) (z := z) (a := a₀) (m := m) (xc := xc)
      (c := tubeLow i k) (C := tubeHigh i b) v hr hδ he (tubeLow_pos i hk)
      st sx sf sg (fun w hw => (read w hw).2) derivatives radius toMark
      (fun t ht => ⟨(slices t ht).2.1,(slices t ht).2.2.1,(slices t ht).2.2.2.2⟩)
      cont (positive z) vec
  refine ⟨m,xc,gradient,?_,⟨toMark,fun t ht =>
    ⟨(slices t ht).1,(slices t ht).2.1,(slices t ht).2.2.1,(slices t ht).2.2.2.2⟩,hit,interval,
    prices,speed,stateLimit,zoom⟩⟩
  have pole : Tendsto (fun t => (T z-t) • fderiv ℝ v.sol (event t (xc t) z))
      (𝓝[<] (T z)) (𝓝 (Wave.Signed.residue e₀ d₀ (pressureArgs Z) (angularGradient T z))) := by
    rw [← res]
    exact matrix
  have ray_ne : R ≠ 0 := by
    intro hn
    have pn : (e₀.scaled ε).ℓ R = 1 := column.1
    rw [hn,map_zero] at pn
    exact zero_ne_one pn
  exact ⟨zero,close,dir,scaled,ray_ne,relation,safe,regular,
    Wave.Signed.family_column hd₀ norm₀ safe regular simple sign gap,numL,numH,den,nonzero,angle z,pole,
    fun localMin => Wave.Signed.first_pressure (u := Z) (sol := v.sol) (path := fun t => event t (xc t) z)
      norm₀ localMin (angle z) regular pole⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.incoming_given_at
