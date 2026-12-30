import MHDFourCusp.EntrancePhysicalDefect

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D HasD Axis db Frame Data)
open Divergence (dt)

def physicalNormalContribution (q : Chart) (p : Point) (w : State) : ℝ :=
  D db (physNormal q w) p - D dt q.Φ p * D db (physMass q w) p -
  ∑ i, q.K i p * D db (physSide q w i) p

def frozenNormalFlux (q : Chart) (p : Point) (w : State) (y : Point) : ℝ :=
  A q y w (PressureRows.tilted (q.frame p).K (q.U y) w - D dt q.Φ p • w)

/-- In the potentially critical normal term the graph coefficients are
frozen, so only the state direction is differentiated. -/
theorem physical_normal_as_state_derivative (q : Chart) (p : Point) (w : State)
    (h : PressureWord.Smooth q p) :
    physicalNormalContribution q p w = D db (frozenNormalFlux q p w) p := by
  obtain ⟨hQ,hN,hS⟩ := physical_test_coefficients_differentiable q p w h
  have hK (i : Axis) := (HasD.const p db (q.K i p)).smul (HasD.eval (hS i) db)
  have hd := ((HasD.eval hN db).sub
    ((HasD.const p db (D dt q.Φ p)).smul (HasD.eval hQ db))).sub (HasD.sum hK)
  have he : (fun y => physNormal q w y - D dt q.Φ p • physMass q w y -
      ∑ i, q.K i p • physSide q w i y) =ᶠ[𝓝 p] frozenNormalFlux q p w :=
    Eventually.of_forall fun y => by
      simp only [frozenNormalFlux, physNormal, physMass, physSide, PressureRows.tilted,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, map_sub, map_sum, map_smul]
      have hk : (q.frame p).K = fun i => q.K i p := rfl
      rw [hk]
      abel
  simpa only [physicalNormalContribution, zero_smul, zero_add, smul_eq_mul, zero_mul] using
    (hd.congr he).value.symm

/-- Eigenvalue differentiation only in U, at fixed physical slope. -/
theorem normal_state_eigen_pair (q : Chart) (p : Point) (h : q.Valid p) (F : State) :
    let f := q.frame p
    A q p f.R (f.AU F f.R) = f.ΛU F * A q p f.R f.R := by
  let f := q.frame p
  let d : Data := ⟨F,0,0,0,0⟩
  have hd := PressureRows.Eigen.Regular.eigen_D (q := q.data p) (e := q.e)
    h.eigen h.ambient d
  have hM : f.M f.R = 0 := h.base.eigen
  have hderiv : f.M' d f.R = f.AU F f.R - f.ΛU F • f.R := by
    rw [Frame.M'_eq, Frame.MU_apply, Frame.skew]
    simp [d]
  have hsum : f.AU F f.R - f.ΛU F • f.R + f.M (f.R' d) = 0 := by
    rw [← hderiv]
    exact hd
  have hpair := congrArg (A q p f.R) hsum
  have hzero : A q p f.R (f.M (f.R' d)) = 0 := by
    change metric (q.U p) f.R (PressureEnergy.normal (q.U p) f.K f.Λ (f.R' d)) = 0
    rw [← PressureEnergy.normal_adj h.ambient]
    change A q p (f.M f.R) (f.R' d) = 0
    rw [hM]
    simp
  simp only [map_add, map_sub, map_smul, smul_eq_mul, map_zero, hzero, add_zero] at hpair
  exact sub_eq_zero.mp hpair

/-- The full critical normal contribution on the acoustic/magnetosonic
eigenline. The derivative of the symmetrizer on this line carries J. -/
theorem physical_normal_eigenline (q : Chart) (p : Point) (h : PressureWord.Smooth q p) :
    let f := q.frame p
    let F := D db q.U p
    physicalNormalContribution q p f.R =
      f.ΛU F * A q p f.R f.R + (q.J p * f.σ) * D db (physMass q f.R) p := by
  let f := q.frame p
  let F := D db q.U p
  let R := f.R
  let u := q.U p
  have hU := HasD.eval (h.valid.state_smooth.differentiableAt (by decide)) db
  have hin : HasD p db (fun y : Point => (q.U y, f.K)) (F,0) :=
    hU.prod (HasD.const p db f.K)
  have hp := HasD.comp (f := fun y : Point => (q.U y, f.K))
    (PressureRows.pencil_D (w := (u, f.K)) h.valid.ambient (F,0)) hin
  have hp' : HasD p db (fun y => PressureRows.tilted f.K (q.U y)) (f.AU F) := by
    apply hp.change
    change f.AU F - (∑ i : Axis, (0 : ℝ) • transverse i u) = f.AU F
    have hz (i : Axis) : (0 : ℝ) • transverse i u = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, zero_smul]
    simp only [hz, Finset.sum_const_zero, sub_zero]
  have hR := HasD.const p db R
  have hv := (hp'.apply hR).sub ((HasD.const p db (D dt q.Φ p)).smul hR)
  have hv' : HasD p db (fun y => PressureRows.tilted f.K (q.U y) R -
      D dt q.Φ p • R) (f.AU F R) := hv.change (by simp)
  have hA : DifferentiableAt ℝ (A q) p := h.frame.A.differentiableAt le_rfl
  have hA' := (HasD.eval hA db).apply hR
  have hQ : D db (physMass q R) p = D db (A q) p R R := by
    simpa only [physMass, zero_smul, map_zero, add_zero] using (hA'.apply hR).value
  have hker : PressureRows.tilted f.K u R - D dt q.Φ p • R = (q.J p * f.σ) • R := by
    have hr : PressureRows.tilted f.K u R - f.Λ • R = 0 := h.valid.base.eigen
    rw [h.valid.base.values.1]
    change PressureRows.tilted f.K u R - (f.Λ - q.J p * f.σ) • R = _
    rw [sub_smul]
    calc
      _ = (PressureRows.tilted f.K u R - f.Λ • R) + (q.J p * f.σ) • R := by abel
      _ = _ := by rw [hr, zero_add]
  change physicalNormalContribution q p R =
    f.ΛU F * A q p R R + (q.J p * f.σ) * D db (physMass q R) p
  rw [physical_normal_as_state_derivative q p R h]
  have hh := (hA'.apply hv').value
  change D db (frozenNormalFlux q p R) p = _ at hh
  rw [hh, hker, hQ, normal_state_eigen_pair q p h.valid F]
  simp only [map_zero, add_zero, map_smul, smul_eq_mul]
  ring

theorem physical_normal_eigenline_spacing
    (q : Chart) (p : Point) (h : PressureWord.Smooth q p) :
    let f := q.frame p
    let R := f.R
    physicalNormalContribution q p R =
      (D dt q.J p + f.σ * D db q.J p - ∑ i, f.d i * D (PressureRows.dy i) q.J p) *
        physMass q R p +
      q.J p * (D db (fun y => (q.frame y).σ) p * physMass q R p +
        f.σ * D db (physMass q R) p) := by
  let f := q.frame p
  let R := f.R
  have hJ : DifferentiableAt ℝ q.J p := h.frame.J.differentiableAt le_rfl
  have hσ : DifferentiableAt ℝ (fun y => (q.frame y).σ) p :=
    h.frame.drift.differentiableAt le_rfl
  have hs := PressureEnergy.Solution.spacing h.valid (fun _ => 0) 0
  change PressureEnergy.partialD .t q.J p + f.σ * PressureEnergy.partialD .a q.J p -
    f.dot (fun i => PressureEnergy.partialD (.y i) q.J p) +
    q.J p * PressureEnergy.partialD .a (fun y => (q.frame y).σ) p = f.ΛU f.F at hs
  simp only [Frame.dot, PressureEnergy.partial_eq hJ, PressureEnergy.partial_eq hσ] at hs
  have hf : f.F = D db q.U p := PressureRows.Chart.F_eq h.valid.positive.ne'
  have hs' : D dt q.J p + f.σ * D db q.J p -
       (∑ i, f.d i * D (PressureRows.dy i) q.J p) +
       q.J p * D db (fun y => (q.frame y).σ) p = f.ΛU (D db q.U p) := by
    rw [← hf]
    exact hs
  have he := physical_normal_eigenline q p h
  change physicalNormalContribution q p R =
      f.ΛU (D db q.U p) * physMass q R p + (q.J p * f.σ) * D db (physMass q R) p at he
  dsimp only
  rw [he, ← hs']
  ring

/-- On the characteristic component alone the critical normal
physical-state term retains the signed actual tilted spacing rate.
The other terms remain explicit and require separate prefix bounds. -/
theorem affine_normal_eigenline_spacing
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (PressureRows.dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (h : PressureWord.Smooth q (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let J := q.J ∘ affineClock t d₀ g
    let f := q.frame p
    let R := f.R
    let a := fun i : Axis => t x * D (PressureRows.dy i) g x
    g x * physicalNormalContribution q p R =
      (1 + ∑ i, a i * f.d i) * D dt J x * physMass q R p +
      g x * (f.σ * D db J x - ∑ i, f.d i * D (PressureRows.dy i) J x) * physMass q R p +
      g x * q.J p * (D db (fun y => (q.frame y).σ) p * physMass q R p +
        f.σ * D db (physMass q R) p) := by
  let p := affineClock t d₀ g x
  let J := q.J ∘ affineClock t d₀ g
  let a := fun i : Axis => t x * D (PressureRows.dy i) g x
  have hd : DifferentiableAt ℝ q.J p := h.frame.J.differentiableAt le_rfl
  have grad (i : Axis) := PressureRows.entrance_clock_native_gradient
    t dt db (PressureRows.dy i) d₀ g x q.J J ht hb (hy i) hg h0 hgb hn hd
    (Filter.EventuallyEq.rfl)
  have ht' : D dt q.J p = (g x)⁻¹ * D dt J x := (grad 0).1
  have hb' : D db q.J p = D db J x := (grad 0).2.1
  have hy' (i : Axis) : D (PressureRows.dy i) q.J p =
      D (PressureRows.dy i) J x - (a i / g x) * D dt J x := (grad i).2.2
  change g x * physicalNormalContribution q p (q.frame p).R = _
  rw [physical_normal_eigenline_spacing q p h, ht', hb']
  simp only [hy', Fin.sum_univ_two]
  field_simp [hn]
  <;> ring

/-- Direct compression-rate identity on an affine tilted slice.
It does not differentiate the rate in time: the main term is the
genuinely nonlinear eigenvalue derivative along R. -/
theorem affine_spacing_state_balance
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (PressureRows.dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (h : PressureWord.Smooth q (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let J := q.J ∘ affineClock t d₀ g
    let f := q.frame p
    let a := fun i : Axis => t x * D (PressureRows.dy i) g x
    (1 + ∑ i, a i * f.d i) * D dt J x =
      g x * (f.ΛU f.R + q.J p * f.ΛU f.V -
        f.σ * D db J x + (∑ i, f.d i * D (PressureRows.dy i) J x) -
        q.J p * D db (fun y => (q.frame y).σ) p) := by
  let p := affineClock t d₀ g x
  let J := q.J ∘ affineClock t d₀ g
  let a := fun i : Axis => t x * D (PressureRows.dy i) g x
  let f := q.frame p
  have hJ : DifferentiableAt ℝ q.J p := h.frame.J.differentiableAt le_rfl
  have hσ : DifferentiableAt ℝ (fun y => (q.frame y).σ) p :=
    h.frame.drift.differentiableAt le_rfl
  have hs := PressureEnergy.Solution.spacing h.valid (fun _ => 0) 0
  change PressureEnergy.partialD .t q.J p + f.σ * PressureEnergy.partialD .a q.J p -
    f.dot (fun i => PressureEnergy.partialD (.y i) q.J p) +
    q.J p * PressureEnergy.partialD .a (fun y => (q.frame y).σ) p = f.ΛU f.F at hs
  simp only [Frame.dot, PressureEnergy.partial_eq hJ, PressureEnergy.partial_eq hσ,
    Frame.F, map_add, map_smul, smul_eq_mul] at hs
  have grad (i : Axis) := PressureRows.entrance_clock_native_gradient
    t dt db (PressureRows.dy i) d₀ g x q.J J ht hb (hy i) hg h0 hgb hn hJ
    (Filter.EventuallyEq.rfl)
  have ht' : D dt q.J p = (g x)⁻¹ * D dt J x := (grad 0).1
  have hb' : D db q.J p = D db J x := (grad 0).2.1
  have hy' (i : Axis) : D (PressureRows.dy i) q.J p =
      D (PressureRows.dy i) J x - (a i / g x) * D dt J x := (grad i).2.2
  change D dt q.J p + f.σ * D db q.J p -
    (∑ i, f.d i * D (PressureRows.dy i) q.J p) +
    q.J p * D db (fun y => (q.frame y).σ) p = f.ΛU f.R + q.J p * f.ΛU f.V at hs
  rw [ht', hb'] at hs
  simp only [hy', Fin.sum_univ_two] at hs
  change (1 + ∑ i, a i * f.d i) * D dt J x =
    g x * (f.ΛU f.R + q.J p * f.ΛU f.V - f.σ * D db J x +
      (∑ i, f.d i * D (PressureRows.dy i) J x) -
      q.J p * D db (fun y => (q.frame y).σ) p)
  simp only [Fin.sum_univ_two]
  have hm := congrArg (fun v : ℝ => g x * v) hs
  field_simp [hn] at hm
  linear_combination hm

/-- A local pointwise compression criterion on the actual tilted
core. The small-spacing hypothesis is algebraic and does not use a
time derivative of the compression rate or a moving minimizing label. -/
theorem affine_spacing_rate_of_core
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (PressureRows.dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hgpos : 0 < g x) (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (κ S B P ρmax : ℝ) (hκ : 0 < κ) (hB : 0 ≤ B)
    (hprincipal : let p := affineClock t d₀ g x
      let f := q.frame p
      f.ΛU f.R ≤ -κ)
    (hregular : let p := affineClock t d₀ g x
      let f := q.frame p
      |f.ΛU f.V - D db (fun y => (q.frame y).σ) p| ≤ S)
    (hspatial : let p := affineClock t d₀ g x
      let J := q.J ∘ affineClock t d₀ g
      |D db J x| ≤ B * Real.sqrt (q.J p) ∧
        ∀ i : Axis, |D (PressureRows.dy i) J x| ≤ B * Real.sqrt (q.J p))
    (hcoeff : let p := affineClock t d₀ g x
      let f := q.frame p
      |f.σ| + ∑ i, |f.d i| ≤ P)
    (hsmall : let p := affineClock t d₀ g x
      q.J p*S + P*(B*Real.sqrt (q.J p)) ≤ κ/2)
    (hρ : let p := affineClock t d₀ g x
      let ρ := 1 + ∑ i : Axis, (t x * D (PressureRows.dy i) g x) * (q.frame p).d i
      0 < ρ ∧ ρ ≤ ρmax) :
    g x * κ / (2*ρmax) ≤ -D dt (q.J ∘ affineClock t d₀ g) x := by
  let p := affineClock t d₀ g x
  let J := q.J ∘ affineClock t d₀ g
  let f := q.frame p
  let ρ := 1 + ∑ i : Axis, (t x * D (PressureRows.dy i) g x) * f.d i
  let M := B * Real.sqrt (q.J p)
  obtain ⟨hρpos,hρmax⟩ : 0 < ρ ∧ ρ ≤ ρmax := hρ
  obtain ⟨hspb,hspy⟩ : |D db J x| ≤ M ∧ ∀ i : Axis, |D (PressureRows.dy i) J x| ≤ M := hspatial
  have hM : 0 ≤ M := mul_nonneg hB (Real.sqrt_nonneg _)
  have hj : 0 ≤ q.J p := h.valid.positive.le
  have hR : f.ΛU f.R ≤ -κ := hprincipal
  have hE : f.ΛU f.V - D db (fun y => (q.frame y).σ) p ≤ S :=
    (le_abs_self _).trans hregular
  have hP : |f.σ| + ∑ i, |f.d i| ≤ P := hcoeff
  have hsmall' : q.J p*S + P*M ≤ κ/2 := hsmall
  have hnormal : -(f.σ * D db J x) ≤ |f.σ| *M := by
    calc
      _ ≤ |-(f.σ * D db J x)| := le_abs_self _
      _ = |f.σ| * |D db J x| := by rw [abs_neg, abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hspb (abs_nonneg _)
  have hside (i : Axis) : f.d i * D (PressureRows.dy i) J x ≤ |f.d i| *M := by
    calc
      _ ≤ |f.d i * D (PressureRows.dy i) J x| := le_abs_self _
      _ = |f.d i| * |D (PressureRows.dy i) J x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hspy i) (abs_nonneg _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hside i
  rw [← Finset.sum_mul] at hsum
  have hPM := mul_le_mul_of_nonneg_right hP hM
  have hJerr := mul_le_mul_of_nonneg_left hE hj
  have hbr : f.ΛU f.R + q.J p * f.ΛU f.V - f.σ * D db J x +
      (∑ i, f.d i * D (PressureRows.dy i) J x) -
      q.J p * D db (fun y => (q.frame y).σ) p ≤ -κ/2 := by
    linarith only [hR, hnormal, hsum, hPM, hJerr, hsmall']
  have hs : ρ * D dt J x = g x * (f.ΛU f.R + q.J p * f.ΛU f.V -
      f.σ * D db J x + (∑ i, f.d i * D (PressureRows.dy i) J x) -
      q.J p * D db (fun y => (q.frame y).σ) p) :=
    affine_spacing_state_balance q t d₀ g x ht hb hy hg h0 hgb hgpos.ne' h
  have hz : ρ * D dt J x ≤ -(g x * κ / 2) := by
    rw [hs]
    calc
      _ ≤ g x * (-κ/2) := mul_le_mul_of_nonneg_left hbr hgpos.le
      _ = _ := by ring
  have hn' : 0 ≤ -D dt J x := by
    have ht' : ρ * D dt J x ≤ ρ * 0 := by
      rw [mul_zero]
      exact hz.trans (neg_nonpos.mpr (by positivity))
    exact neg_nonneg.mpr ((mul_le_mul_left hρpos).mp ht')
  have hlast := mul_le_mul_of_nonneg_right hρmax hn'
  have hlower : g x * κ / 2 ≤ ρ * (-D dt J x) := by
    rw [mul_neg]
    simpa only [neg_neg] using neg_le_neg hz
  have hrate : g x * κ ≤ -D dt J x * (2*ρmax) := by
    calc
      _ = 2 * (g x * κ / 2) := by ring
      _ ≤ 2 * (ρ * (-D dt J x)) := mul_le_mul_of_nonneg_left hlower (by norm_num)
      _ ≤ 2 * (ρmax * (-D dt J x)) := mul_le_mul_of_nonneg_left hlast (by norm_num)
      _ = _ := by ring
  exact (div_le_iff₀ (mul_pos (by norm_num) (hρpos.trans_le hρmax))).2 hrate

end MHDFourCusp.MHD.PressureWord.Top
