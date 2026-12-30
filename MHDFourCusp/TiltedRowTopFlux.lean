import MHDFourCusp.TiltedRowTopFixed
import MHDFourCusp.TiltedCellSignedMass
import MHDFourCusp.TiltedPrimalPaidWindow

/-!
# Paying the native top remainder in the actual tilted density

The factor of two below comes from the tilted mass alone. In particular
we do not convert the leading endpoint via a packed norm or sum the
number of words into its coefficient. Only the integrable fee uses the
entrance window.
-/
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Set
open Recovery.Product
open StripNorm (topWords)
open scoped ContDiff

variable (d : NativeData)

def topDensity (α : Word) : ℝ :=
  affineColumnCurrent d.q (d.W α) d.t d.d₀ d.g .t d.x

theorem topState_mass (r : d.Regular) (α : Word) :
    d.J * d.topState α ≤ 2 * d.topDensity α := by
  let W := clockMass d.q d.p d.a
  let V := d.topTest α
  have hv := r.smooth.valid
  have hW (z : State) : Top.A d.q d.p z z ≤ 2 * W z := by
    have h := clockMass_lower d.q d.p hv d.a z r.speed
    have hz := ConeSpeed.metric_nonneg hv.ambient z
    rw [metricLength, Real.sq_sqrt hz] at h
    have ha : (1/2 : ℝ) ≤ 1-(7/4 : ℝ)*∑ i, |d.a i| := by linarith only [r.tilt]
    change metric (d.q.U d.p) z z ≤ 2 * clockMass d.q d.p d.a z
    linarith only [h, mul_le_mul_of_nonneg_right ha hz]
  have hY := Finset.sum_le_sum (s := Finset.univ) fun i _ => hW (V.2 i)
  rw [← Finset.mul_sum] at hY
  have htotal : d.topState α ≤ 2 * (W V.1 + ∑ i, W (V.2 i)) := by
    rw [mul_add]
    exact add_le_add (hW V.1) hY
  have hid : d.topDensity α = d.J * (W V.1 + ∑ i, W (V.2 i)) :=
    affineColumnCurrent_time_signed d.q (d.W α) d.t d.d₀ d.g d.x
  rw [hid, mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left htotal hv.positive.le

theorem topState_charge (r : d.Regular) {κ : ℝ} (hκ : 0 ≤ κ) (α : Word) :
    κ*d.ε*(d.topWeight α*d.topState α) ≤
      (2*κ*d.ε/d.m)*(d.topWeight α*d.topDensity α) := by
  have h := (mul_le_mul_of_nonneg_right r.min (d.topState_nonneg r α)).trans
    (d.topState_mass r α)
  have hw := d.topWeight_nonneg r α
  have he := r.amp
  have hm := r.lower
  calc
    _ = (κ*d.ε*d.topWeight α/d.m)*(d.m*d.topState α) := by field_simp <;> ring
    _ ≤ (κ*d.ε*d.topWeight α/d.m)*(2*d.topDensity α) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem fee_window (r : d.Regular) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hcap : d.m ≤ R*d.ε^50) :
    d.fee C ≤ C*R^((1:ℝ)/10)*d.ε^5*d.m^(-(9:ℝ)/10)*d.S^2 := by
  have h := entrance_amplitude_window (S := d.S) (β := (4:ℝ)/5) (γ := (9:ℝ)/10)
    0 5 r.lower r.amp hR hC hcap (by norm_num) (by norm_num)
  rw [pow_zero, div_one, show (9:ℝ)/10-4/5 = 1/10 by norm_num] at h
  unfold fee
  rw [mul_comm (d.m ^ (-(4/5:ℝ))), neg_div]
  exact h

/-- The cutoff and slope profile are fixed before the order. Even on a
family of cuts approaching zero spacing the coefficient of ε/m is fixed. -/
theorem top_rest_flux_family (b : TopBasis) {D R : ℝ} {W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (reg : NormalRows.Region (symbols b.e) b.K W)
    (hX : IsCompact X) (hD : 1 ≤ D) (hR : 0 ≤ R) :
    ∃ ε₀ > (0:ℝ), ∃ κ, 0 ≤ κ ∧ ∀ n : TopOrder, 1 ≤ n.U → 23 ≤ n.N →
      ∃ C, 0 ≤ C ∧ ∀ ψ, Ξ.Mem ψ → ∀ v : NativeData, v.basis = b → v.order = n → v.t = t →
        v.g = lowerLapse ψ v.ε → v.x ∈ X → v.Regular → 1/2 ≤ v.g v.x →
        SmallCoefficient.Low v.q v.p v.ε D → v.ε ≤ ε₀ → v.m ≤ R*v.ε^50 →
        (∑ α ∈ topWords Index v.N, v.topWeight α * |v.topRestWork α|) ≤
          (κ*v.ε/v.m)*(∑ α ∈ topWords Index v.N, v.topWeight α*v.topDensity α) +
          C*v.ε^5*v.m^(-(9:ℝ)/10)*v.S^2 := by
  obtain ⟨ε₀,hε,κ,hκ,h⟩ := top_rest_small_family b t Ξ reg hX hD
  refine ⟨ε₀,hε,2*κ,by positivity,?_⟩
  intro n hu hn
  obtain ⟨C,hC,hc⟩ := h n hu hn
  refine ⟨C*R^((1:ℝ)/10),mul_nonneg hC (Real.rpow_nonneg hR _),?_⟩
  intro ψ hmem v hb ho ht hg hx r hl low he hcap
  refine (hc ψ hmem v hb ho ht hg hx r hl low he).trans (add_le_add ?_ (v.fee_window r hC hR hcap))
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ => v.topState_charge r hκ α

theorem top_rest_flux (b : TopBasis) {D R : ℝ} {W : Set Q} {X : Set Point}
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (reg : NormalRows.Region (symbols b.e) b.K W)
    (hX : IsCompact X) (hψ : ContDiff ℝ ∞ ψ) (hD : 1 ≤ D) (hR : 0 ≤ R) :
    ∃ ε₀ > (0:ℝ), ∃ κ, 0 ≤ κ ∧ ∀ n : TopOrder, 1 ≤ n.U → 23 ≤ n.N →
      ∃ C, 0 ≤ C ∧ ∀ v : NativeData, v.basis = b → v.order = n → v.t = t →
        v.g = lowerLapse ψ v.ε → v.x ∈ X → v.Regular → 1/2 ≤ v.g v.x →
        SmallCoefficient.Low v.q v.p v.ε D → v.ε ≤ ε₀ → v.m ≤ R*v.ε^50 →
        (∑ α ∈ topWords Index v.N, v.topWeight α * |v.topRestWork α|) ≤
          (κ*v.ε/v.m)*(∑ α ∈ topWords Index v.N, v.topWeight α*v.topDensity α) +
          C*v.ε^5*v.m^(-(9:ℝ)/10)*v.S^2 := by
  obtain ⟨ε₀,hε,κ,hκ,h⟩ := top_rest_flux_family b t (.fixed ψ hψ) reg hX hD hR
  refine ⟨ε₀,hε,κ,hκ,?_⟩
  intro n hu hn
  obtain ⟨C,hC,hc⟩ := h n hu hn
  exact ⟨C,hC,hc ψ (ClockProfiles.fixed_mem ψ hψ)⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.topState_mass
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_rest_flux

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_rest_flux_family
