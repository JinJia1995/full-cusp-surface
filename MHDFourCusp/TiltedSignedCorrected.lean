import MHDFourCusp.TiltedCompanionLoss
import MHDFourCusp.TiltedMixedPrincipal

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart Frame)

theorem project_corrected (c : TimeCoeff) (h : TimeData)
    (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0)
    (hw : ∀ i, c.ℓ (h.w i) = 0) (i : Fin 2) :
    c.P (Corrected.B c h i) = c.Y h i := by
  have hY : c.ℓ (c.Y h i) = 0 := by
    simp [Column.Coeff.Y,map_sub,map_smul,hw i,hV]
  have hPR : c.P c.R = 0 := by
    simp [Column.Coeff.P,hR]
  rw [Corrected.B,map_sub,map_smul,hPR,smul_zero,sub_zero,c.P_fixed _ hY]

def clockMass (q : Chart) (x : Point) (a : Fin 2 → ℝ) (z : State) : ℝ :=
  metric (q.U x) z (z - ∑ i, a i • (q.frame x).D i z)

theorem clockMass_lower (q : Chart) (x : Point) (hv : q.Valid x)
    (a : Fin 2 → ℝ) (z : State)
    (hSpeed : ∀ i : Fin 2, |q.U x (v i.succ)| + ConeSpeed.speed (q.U x) ≤ 7/4) :
    (1-(7/4 : ℝ)*∑ i, |a i|) * (metricLength (q.U x) z)^2 ≤ clockMass q x a z := by
  let A := metric (q.U x)
  have h0 := ConeSpeed.metric_nonneg hv.ambient z
  have hD (i : Fin 2) : |A z ((q.frame x).D i z)| ≤ (7/4 : ℝ) * A z z := by
    change |metric (q.U x) z (symbol i.succ (q.U x) z)| ≤ _
    rw [metric_comm (q.U x) z (symbol i.succ (q.U x) z)]
    exact (ConeSpeed.symbol_bound i.succ hv.ambient z).trans
      (mul_le_mul_of_nonneg_right (hSpeed i) h0)
  have hz : (metricLength (q.U x) z)^2 = A z z := Real.sq_sqrt h0
  have hsum : (∑ i, a i * A z ((q.frame x).D i z)) ≤
      (7/4 : ℝ) * (∑ i, |a i|) * A z z := by
    calc
      _ ≤ ∑ i, |a i * A z ((q.frame x).D i z)| :=
        Finset.sum_le_sum fun _ _ => le_abs_self _
      _ ≤ ∑ i, |a i| * ((7/4 : ℝ) * A z z) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hD i) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  unfold clockMass
  simp only [hz,map_sub,map_sum,map_smul,smul_eq_mul]
  rw [sub_mul,one_mul]
  exact sub_le_sub_left hsum _

/-- Actual corrected-column version of the sharp signed time pairing.
The inputs hV, hw and hR are gauges, not norm estimates. The projected
mixed error remains explicit, and its weighted estimate is separate. -/
theorem actual_clock_signed_corrected (q : Chart) (x : Point) (hv : q.Valid x)
    (a : Fin 2 → ℝ) (h : TimeData) (Remainder : State)
    (K compression : ℝ) (n : ℕ)
    (hc : 0 ≤ compression) (hK : 0 ≤ K)
    (hSpeed : ∀ i : Fin 2, |q.U x (v i.succ)| + ConeSpeed.speed (q.U x) ≤ 7/4)
    (hpos : 0 < 1-(7/4 : ℝ)*∑ i, |a i|)
    (hsmall : (∑ i, |a i|) * (7*K) ≤ (1-(7/4 : ℝ)*∑ i, |a i|)/2)
    (hgauges : let c := (symbols q.e).coeff (pack (q.data x))
      c.ℓ c.V = 0 ∧ (∀ i, c.ℓ (h.w i) = 0) ∧ ∀ i, c.M (c.Ri i) = c.C i c.R)
    (hP : let c := (symbols q.e).coeff (pack (q.data x))
      ∀ u, metricLength (q.U x) (c.P u) ≤ K * metricLength (q.U x) u) :
    let c := (symbols q.e).coeff (pack (q.data x))
    let A := metric (q.U x)
    let Z := c.Z h
    let B := Corrected.B c h
    let pz := clockMass q x a Z
    let pb := ∑ i, clockMass q x a (B i)
    let cross := ∑ i, A (B i) (Coupling.imageB c (explicitJTimeFine c (clockInput a h)) i)
    let q₀ := 1-(7/4 : ℝ)*∑ i, |a i|
    let η := ∑ i, |a i|
    2 * (n : ℝ) * compression * (A Z (Z - clockD c a Z + Remainder) + cross) ≤
      2 * (n : ℝ) * (compression / c.J) * (1 + η^2*K^2/(2*q₀^2)) *
        (c.J * (pz+pb)) + 2 * (n : ℝ) * compression * |A Z Remainder| := by
  let c := (symbols q.e).coeff (pack (q.data x))
  let A := metric (q.U x)
  let Z := c.Z h
  let B := Corrected.B c h
  let N := metricLength (q.U x)
  let b := Real.sqrt (∑ i, A (B i) (B i))
  let pz := clockMass q x a Z
  let pb := ∑ i, clockMass q x a (B i)
  let cross := ∑ i, A (B i) (Coupling.imageB c (explicitJTimeFine c (clockInput a h)) i)
  let q₀ := 1-(7/4 : ℝ)*∑ i, |a i|
  let η := ∑ i, |a i|
  obtain ⟨hV, hw, hr⟩ : c.ℓ c.V = 0 ∧ (∀ i, c.ℓ (h.w i) = 0) ∧
      ∀ i, c.M (c.Ri i) = c.C i c.R := hgauges
  have hR : c.ℓ c.R = 1 := hv.base.normalized
  have hJ : 0 < c.J := hv.positive
  have hdiag (i : Fin 2) : 0 ≤ A (B i) (B i) := ConeSpeed.metric_nonneg hv.ambient _
  have hb (i : Fin 2) : N (B i) ≤ b :=
    Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => A (B j) (B j))
      (fun j _ => hdiag j) (Finset.mem_univ i))
  have hb2 : b^2 = ∑ i, A (B i) (B i) :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => hdiag i)
  have hz : q₀ * (N Z)^2 ≤ pz := clockMass_lower q x hv a Z hSpeed
  have hbc : q₀ * b^2 ≤ pb := by
    rw [hb2,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have hi := clockMass_lower q x hv a (B i) hSpeed
      rwa [metricLength,Real.sq_sqrt (hdiag i)] at hi
  have hcross : |cross| ≤ η * b * (K * N Z + (7*K)*b) := by
    change |(∑ i, metric (q.U x) (B i)
      (Coupling.imageB c (explicitJTimeFine c (clockInput a h)) i))| ≤ _
    rw [clock_companion_pair_sum (q.U x) c a h B hV hw hr]
    unfold clockT
    simp only [← project_corrected c h hR hV hw]
    exact actual_clock_companion_loss q x hv a B Z c.P K b hK hb hP hSpeed
  have hm : A Z (Z - clockD c a Z + Remainder) = pz + A Z Remainder := by
    rw [map_add] <;> rfl
  change 2 * (n : ℝ) * compression * (A Z (Z - clockD c a Z + Remainder) + cross) ≤ _
  rw [hm]
  exact clock_signed_pair_bound η K (7*K) (N Z) b q₀ pz pb cross (A Z Remainder) c.J
    compression n hpos hJ hc hz hbc hsmall hcross

end MHDFourCusp.MHD.PressureWord.Recovery.Product
