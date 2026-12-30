import MHDFourCusp.TiltedRawClockDrift

/-! Quantitative drift of the active-rate numerator on one fixed
label. The only variation of the two clock slopes is linear in the
translated time. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Set
open PressureRows (D Axis db dy Chart Eigen)
open Divergence (dt)
open scoped ContDiff Topology

theorem raw_clock_slope_drift (t : Point →L[ℝ] ℝ)
    (g : Point → ℝ) (x : Point) (r : ℝ) (i : Axis)
    (ht : t dt = 1) (hg : ∀ y (v : ℝ), g (y+v • dt) = g y) :
    rawClockSlope t g (x+r • dt) i - rawClockSlope t g x i =
      r * (D (dy i) g x / g x) := by
  have he : (fun y => g (y+r • dt)) = g := funext fun y => hg y r
  have hd : D (dy i) g (x+r • dt) = D (dy i) g x := by
    rw [D, ← fderiv_comp_add_right (r • dt), he]
    rfl
  rw [rawClockSlope,rawClockSlope,hd,hg x r,map_add,map_smul,ht,smul_eq_mul,mul_one]
  simp only [div_eq_mul_inv]
  ring

/-- The true active numerator can be compared at two same-label
points without estimating V or D_b V on the later cut. -/
theorem raw_rate_drift_fixed_label (q : Chart) (e : Eigen) (ε : ℝ)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x₀ : Point) (r : ℝ) (hε : 0 < ε) (hr : 0 ≤ r) (he : q.e = e.scaled ε)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (htg : ∀ y (v : ℝ), g (y+v • dt) = g y)
    (δ G G₁ B L : ℝ) (hδ : 0 ≤ δ) (hG : 0 ≤ G) (hG₁ : 0 ≤ G₁) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hs : ∀ i : Axis, |rawClockSlope t g (x₀+r • dt) i| ≤ G)
    (hs₁ : ∀ i : Axis, |D (dy i) g x₀ / g x₀| ≤ G₁)
    (hg : ∀ x ∈ ({x₀,x₀+r • dt} : Set Point),
      ContDiffAt ℝ 2 g x ∧ D dt g x = 0 ∧
      (∀ᶠ y in 𝓝 x, D db g y = 0) ∧ g x ≠ 0)
    (hQ : ∀ x ∈ ({x₀,x₀+r • dt} : Set Point),
      let p := affineClock t d₀ g x
      q.Valid p ∧ e.Regular (q.args p))
    (hU : ∀ β : Word, β.length ≤ 2 →
      ‖jet β (q.U ∘ affineClock t d₀ g) (x₀+r • dt) -
        jet β (q.U ∘ affineClock t d₀ g) x₀‖ ≤ δ)
    (hX : ∀ β : Word, β.length ≤ 2 →
      ‖jet β (q.Φ ∘ affineClock t d₀ g) (x₀+r • dt) -
        jet β (q.Φ ∘ affineClock t d₀ g) x₀‖ ≤ δ)
    (hBU : ∀ β ∈ ([[none],[some 0,none]] : List Word),
      ‖jet β (q.U ∘ affineClock t d₀ g) x₀‖ ≤ B)
    (hBX : ∀ β ∈ ([[none],[some 0,none]] : List Word),
      ‖jet β (q.Φ ∘ affineClock t d₀ g) x₀‖ ≤ B)
    (hLip : let F := affineClock t d₀ g
      let z := rawRateInput q ε (F (x₀+r • dt))
      let z₀ := rawRateInput q ε (F x₀)
      |rawRateEval e z-rawRateEval e z₀| ≤ L * ‖z-z₀‖) :
    let F := affineClock t d₀ g
    |rawRateNumerator q (F (x₀+r • dt))-rawRateNumerator q (F x₀)| ≤
      L*((1+G)*δ+(r*G₁)*B)/ε := by
  let x := x₀+r • dt
  let F := affineClock t d₀ g
  have hx₀ : x₀ ∈ ({x₀,x} : Set Point) := by simp
  have hx : x ∈ ({x₀,x} : Set Point) := by simp
  obtain ⟨hgd,hg0,hgb,hgn⟩ := hg x hx
  obtain ⟨hgd₀,hg00,hgb₀,hgn₀⟩ := hg x₀ hx₀
  obtain ⟨hQx,hR⟩ := hQ x hx
  obtain ⟨hQ₀,hR₀⟩ := hQ x₀ hx₀
  have hclock (i : Axis) : |rawClockSlope t g x i-rawClockSlope t g x₀ i| ≤ r*G₁ := by
    dsimp only [x]
    rw [raw_clock_slope_drift t g x₀ r i ht htg,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hs₁ i) hr
  have hdata := pulled_raw_input_increment q ε t d₀ g x x₀ δ G (r*G₁) B
    hδ hG (mul_nonneg hr hG₁) hB hU hX hBU hBX hs hclock
  have e₁ := raw_rate_input_on_clock q ε t d₀ g x ht hb hy hgd hg0 hgb hgn hQx
  have e₀ := raw_rate_input_on_clock q ε t d₀ g x₀ ht hb hy hgd₀ hg00 hgb₀ hgn₀ hQ₀
  have hdata' : ‖rawRateInput q ε (F x)-rawRateInput q ε (F x₀)‖ ≤
      (1+G)*δ+(r*G₁)*B := by
    dsimp only [F]
    rw [e₁,e₀]
    exact hdata
  exact (raw_rate_from_jet_drift q e (F x) (F x₀) ε L hQx hQ₀ hε he hR hR₀ hLip).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdata' hL) hε.le)

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_rate_drift_fixed_label
