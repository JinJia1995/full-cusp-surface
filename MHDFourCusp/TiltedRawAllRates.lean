import MHDFourCusp.TiltedRawEntrySpacing

/-! The same raw numerator controls every label. The term
sigma times the normal derivative of the spacing is already in
the divergence of J sigma; it does not have to be estimated. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set
open PressureRows (Chart D HasD Axis db dy)
open Divergence (dt)

/-- Exact compression rate at any label in the actual tilted chart.
There is no divided normal residual, even off the minimum. -/
theorem affine_rate_raw_all_labels (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (hρ : clockSlopeFactor q t d₀ g x ≠ 0)
    (h : PressureWord.Smooth q (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x;
    -(D dt (q.J ∘ F) x) = affineBranchRate q t d₀ g x +
      (g x / clockSlopeFactor q t d₀ g x) *
        (rawRateNumerator q p - ∑ i : Axis, (q.frame p).d i * D (dy i) (q.J ∘ F) x) := by
  let F := affineClock t d₀ g
  let p := F x
  let J := q.J ∘ F
  let f := q.frame p
  let A := g x / clockSlopeFactor q t d₀ g x
  let grad := ∑ i : Axis, f.d i * D (dy i) J x
  have hF : HasD x db F db := by
    simpa only [F,affineClock,hgb,mul_zero,zero_smul,add_zero] using
      (PressureRows.clockChange_side t dt g x db hg hb).add (HasD.const x db d₀)
  have hd := (h.valid.J_D db).comp hF
  have hbJ : D db J x = D db q.J p := hd.value.trans (h.valid.J_D db).value.symm
  have hrate := affine_rate_split q t d₀ g x ht hb hy hg h0 hgb hn hρ h
  change -(D dt J x) = affineBranchRate q t d₀ g x +
    A*(f.σ * D db J x-grad) + q.J p*(A*(D db (fun y => (q.frame y).σ) p-f.ΛU f.V)) at hrate
  change -(D dt J x) = affineBranchRate q t d₀ g x + A*(rawRateNumerator q p-grad)
  rw [hbJ] at hrate
  rw [rawRateNumerator_at_entry q p h.valid]
  change -(D dt J x) = affineBranchRate q t d₀ g x + A*
    ((q.J p*(D db (fun y => (q.frame y).σ) p-f.ΛU f.V)+D db q.J p*f.σ)-grad)
  linear_combination hrate

private theorem sqrt_sum_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a+Real.sqrt b := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  nlinarith only [Real.sq_sqrt ha,Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The entrance comparison separates the genuinely critical
constant error from the integrable half-power and linear ones. -/
theorem raw_numerator_all_label_bound (q : Chart) (p p₀ : Point) (h₀ : q.Valid p₀)
    {j η R S H Δ : ℝ} (hj : 0 ≤ j) (hη : 0 ≤ η)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hH : 0 ≤ H)
    (hJ₀ : q.J p₀ ≤ j+η)
    (hreg₀ : |D db (fun y => (q.frame y).σ) p₀ - (q.frame p₀).ΛU (q.frame p₀).V| ≤ R)
    (hsig₀ : |(q.frame p₀).σ| ≤ S) (hgrad₀ : |D db q.J p₀| ≤ H*Real.sqrt (q.J p₀))
    (hdrift : |rawRateNumerator q p-rawRateNumerator q p₀| ≤ Δ) :
    |rawRateNumerator q p| ≤ (Δ+R*η+H*S*Real.sqrt η) + (H*S)*Real.sqrt j + R*j := by
  have hgrad : |D db q.J p₀| ≤ H *(Real.sqrt j+Real.sqrt η) :=
    hgrad₀.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hJ₀).trans (sqrt_sum_le hj hη)) hH)
  have hF₀ : |rawRateNumerator q p₀| ≤ (j+η)*R + H*(Real.sqrt j+Real.sqrt η)*S := by
    rw [rawRateNumerator_at_entry q p₀ h₀]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg h₀.positive.le]
    exact add_le_add (mul_le_mul hJ₀ hreg₀ (abs_nonneg _) (add_nonneg hj hη))
      (mul_le_mul hgrad hsig₀ (abs_nonneg _) (by positivity))
  have hsum := abs_add_le (rawRateNumerator q p - rawRateNumerator q p₀) (rawRateNumerator q p₀)
  rw [sub_add_cancel] at hsum
  exact hsum.trans ((add_le_add hdrift hF₀).trans_eq (by ring))

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.affine_rate_raw_all_labels
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_numerator_all_label_bound
