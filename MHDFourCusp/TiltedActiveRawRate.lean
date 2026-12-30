import MHDFourCusp.TiltedMinimumBudget

/-! At an active longitudinal minimum, the regular correction to
compression is a derivative of a raw flux. This does not recover
the full residual estimate away from the minimum. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter
open PressureRows (Chart Frame D HasD db dy Axis)
open PressureEnergy (Box event Space)
open Divergence (dt)
open scoped Topology

def rawNormalError (q : Chart) (p : Point) : State :=
  D db q.U p - q.e.vector (q.args p)

def rawNormalFlux (q : Chart) (p : Point) : ℝ :=
  let f := q.frame p;
  -(f.ℓ (f.M (rawNormalError q p) + q.J p • f.div f.W))

theorem rawNormalError_eq (q : Chart) {p : Point} (h : q.J p ≠ 0) :
    rawNormalError q p = q.J p • (q.frame p).V := by
  change _ = q.J p • ((q.J p)⁻¹ •
    (D db q.U p - q.e.vector (q.args p)))
  rw [smul_inv_smul₀ h]
  rfl

theorem rawNormalFlux_eq (q : Chart) {p : Point} (h : q.J p ≠ 0) :
    rawNormalFlux q p = q.J p * (q.frame p).σ := by
  rw [rawNormalFlux, rawNormalError_eq q h]
  dsimp only
  rw [map_smul, ← smul_add, map_smul, PressureRows.Frame.σ, PressureRows.Frame.G]
  simp only [smul_eq_mul, mul_neg, neg_mul]

/-- Differentiate the raw product before applying the active minimum
condition. The only remaining residual coefficient outside the
raw flux is multiplied by the longitudinal derivative of spacing. -/
theorem rawNormalFlux_derivative (q : Chart) {p : Point} (h : q.Valid p) :
    D db (rawNormalFlux q) p =
      D db q.J p * (q.frame p).σ + q.J p * D db (fun y => (q.frame y).σ) p := by
  have hpos : ∀ᶠ y in 𝓝 p, 0 < q.J y :=
    continuousAt_const.eventually_lt (h.J_D db).diff.continuousAt h.positive
  have he : (fun y => q.J y • (q.frame y).σ) =ᶠ[𝓝 p] rawNormalFlux q := by
    filter_upwards [hpos] with y hy
    exact (rawNormalFlux_eq q hy.ne').symm
  have hu := ((h.J_D db).smul (h.σ_D db)).congr (g := rawNormalFlux q) he
  rw [← (h.J_D db).value, ← (h.σ_D db).value] at hu
  exact hu.value

/-- For every active label with zero longitudinal derivative of
spacing, the compression test uses only this raw expression. -/
theorem affine_regular_rate_raw_at_min (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (h : q.Valid (affineClock t d₀ g x))
    (hd : D db q.J (affineClock t d₀ g x) = 0) :
    let p := affineClock t d₀ g x
    q.J p * affineRegularRate q t d₀ g x =
      (g x / clockSlopeFactor q t d₀ g x) *
        (D db (rawNormalFlux q) p - (q.frame p).ΛU (rawNormalError q p)) := by
  let p := affineClock t d₀ g x
  have hz := rawNormalFlux_derivative q h
  rw [hd,zero_mul,zero_add] at hz
  dsimp only
  rw [rawNormalError_eq q h.positive.ne',map_smul,hz]
  change q.J p * ((g x / clockSlopeFactor q t d₀ g x) *
      (D db (fun y => (q.frame y).σ) p - (q.frame p).ΛU (q.frame p).V)) = _
  simp only [smul_eq_mul]
  ring

/-- The conversion between the two clocks leaves label differentiation
unchanged. Apply the stationary-minimum identity on the same
full periodic cut used by the signed balance. -/
theorem affine_active_rate_raw (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (b : Box) (s : ℝ) (z : Cell b)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g (event s z))
    (h0 : D dt g (event s z) = 0) (hgb : D db g (event s z) = 0)
    (hn : g (event s z) ≠ 0) (hρ : clockSlopeFactor q t d₀ g (event s z) ≠ 0)
    (hs : PressureWord.Smooth q (affineClock t d₀ g (event s z)))
    (hper : ∀ i : Axis, Function.Periodic (q.J ∘ affineClock t d₀ g) (b.shift i))
    (hlo : b.lo 0 < (z : Space) 0) (hhi : (z : Space) 0 < b.hi 0)
    (hmin : ∀ y : Cell b, cutLevel b (q.J ∘ affineClock t d₀ g) s z ≤
      cutLevel b (q.J ∘ affineClock t d₀ g) s y) :
    let x := event s z
    let p := affineClock t d₀ g x;
    -(D dt (q.J ∘ affineClock t d₀ g) x) = affineBranchRate q t d₀ g x +
      (g x / clockSlopeFactor q t d₀ g x) *
        (D db (rawNormalFlux q) p - (q.frame p).ΛU (rawNormalError q p)) := by
  let x := event s z
  let F := affineClock t d₀ g
  have hgb' : D db g x = 0 := hgb
  have hF : HasD x db F db := by
    simpa only [F, affineClock, hgb', mul_zero, zero_smul, add_zero] using
      (PressureRows.clockChange_side t dt g x db hg hb).add (HasD.const x db d₀)
  have hj := (hs.valid.J_D db).comp hF
  have hD := hj.diff
  have hZ := longitudinal_cut_direction_zero (q.J ∘ F) b s z hD hlo hhi hmin
  have hd : D db q.J (F x) = 0 := by
    rw [(hs.valid.J_D db).value, ← hj.value]
    exact hZ
  have hGrad := affineGradient_zero_of_active q t d₀ g b s z hD hper hlo hhi hmin
  have hrate := affine_rate_split q t d₀ g x ht hb hy hg h0 hgb hn hρ hs
  dsimp only at hrate ⊢
  rw [hrate,hGrad,add_zero]
  exact congrArg (fun w => affineBranchRate q t d₀ g x + w)
    (affine_regular_rate_raw_at_min q t d₀ g x hs.valid hd)

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.affine_regular_rate_raw_at_min

#print axioms MHDFourCusp.MHD.PressureWord.Top.affine_active_rate_raw
