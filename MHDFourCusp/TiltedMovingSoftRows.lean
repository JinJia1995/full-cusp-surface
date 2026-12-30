import MHDFourCusp.TiltedMovingSoftBack
import MHDFourCusp.TiltedMovingSoftCurl
import MHDFourCusp.TiltedMovingSoftCore

/-!
# Signed work in the short pressure rows

The genuine minimum m is kept on all physical losses. The
derivative powers at w are those of the two lower currents.
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8100
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureRows (Axis)
open Recovery.Product
open LowerMaterial
open Higher (plainSize)
open scoped ContDiff

def plainCurlCost (k : Cut) (P A B Γ : ℝ) :=
  (Hierarchy.lower k.N).card * (B * normalCurlCost k.N P A Γ)

def plainRowCost (k : Cut) (b : RowBounds) (ε c P A B K H Γ : ℝ) :=
  |k.backgroundCost A P B K H ε (k.transverseCost b P Γ)| +
    |k.spacingCost b P A| + |k.plainCurlCost P A B Γ| + |c*B|

private theorem collect_rows {m E u f n s o a b r Z Y X l : ℝ}
    (hm : 0 < m) (hm₁ : m ≤ 1) (hE : 0 ≤ E)
    (hu : u ≤ l) (hu₀ : 0 ≤ u) (heq : r = a + o - b)
    (hf : f + n/2 + s/2 ≤ r + u/2*E)
    (ha : a ≤ (n+s)/8 + spatialLoss m * Z * E)
    (ho : o ≤ (n+s+u*E)/8 + m ^ (-(4/5:ℝ)) * Y * E)
    (hb : -b ≤ m ^ (-(4/5:ℝ)) * X * E) :
    f + (n+s)/4 ≤ spatialLoss m * (|Z| + |Y| + |X| + |l|) * E := by
  have hμ := spatialLoss_one hm hm₁
  have le : m ^ (-(4/5:ℝ)) ≤ spatialLoss m :=
    Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by norm_num)
  have aux (v : ℝ) : m ^ (-(4/5:ℝ)) * v * E ≤ spatialLoss m * |v| * E :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hm.le _)).trans
      (mul_le_mul_of_nonneg_right le (abs_nonneg _))) hE
  have hZ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self Z) (zero_le_one.trans hμ)) hE
  have hl := mul_le_mul_of_nonneg_right
    ((hu.trans (le_abs_self l)).trans (le_mul_of_one_le_left (abs_nonneg _) hμ)) hE
  linarith only [heq,hf,ha,ho,hb,hZ,aux X,aux Y,hl,mul_nonneg hu₀ hE]

variable {k : Cut} {b : RowBounds} {x : Point} {m w ε M L c P A B K C H R D Γ : ℝ}

theorem curl_sum_at (hd : (k.row b x m ε M L P A).Regular)
    (hΓ : normalClockSize k.t k.g k.N x ≤ Γ)
    (hw : w ∈ Set.Ioc 0 1) (hmw : m ≤ w) (hl : |k.g x| ≤ B) :
    -k.squareSum w (k.curl x) ≤ m ^ (-(4/5:ℝ)) * k.plainCurlCost P A B Γ *
      (plainSize k.q k.F ε k.N w x)^2 := by
  let S := plainSize k.q k.F ε k.N w x
  let I := Hierarchy.lower k.N
  let D := normalCurlCost k.N P A Γ
  have hp := zero_le_one.trans hd.physical.one
  have ha : 0 ≤ A := (norm_nonneg (k.G.fields.A (k.F x))).trans hd.metric
  have hγ := (normalClockSize_nonneg k.t k.g k.N x).trans hΓ
  have hd₀ : 0 ≤ D := normalCurlCost_nonneg _ hp ha hγ
  have hc : |k.g x| * ε * D ≤ B*D :=
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) hd.amp_le).trans hl) hd₀
  have each (α : Word) (hα : α ∈ I) :
      -((w^power α)^2 * k.curl x α) ≤ m ^ (-(4/5:ℝ)) * (B * D) * S^2 := by
    have hrow := curl_row_at k.q k.t k.d₀ k.g k.cut k.ν x α k.N w ε P Γ
      hd.time hd.normal hd.side hd.clock hd.valid hd.inverse
      (normal_curl_slope_smooth k.t hd.clock_smooth hd.lapse.ne') hd.state_smooth (hd.word_diff α hα)
      hw.1 hd.amp.le hd.amp_le hγ hw.2 (hd.lower.le.trans hd.min) hd.spacing
      (Hierarchy.below hα).le hd.physical
      (fun i β pos len => (clock_letter_bound k.t k.g k.N x i β pos len).trans hΓ)
      (List.length_pos_iff.mpr (Finset.mem_erase.mp hα).1) A
      hd.speed hd.tilt hd.multiplier hd.metric
    rw [← mul_neg]
    refine (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)).trans ?_
    rw [mul_assoc (m ^ (-(4/5:ℝ)))]
    exact curl_price_at α hd.lower hmw hw.2 hd.min (mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (hrow.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg S)))
  rw [squareSum,← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum each).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold plainCurlCost I D S
  ring

theorem Core.plain_rows (h : k.Core x m ε M L c P A B K C)
    (a : k.BackgroundData x ε c M L A P H R D)
    (hd : (k.row b x m ε M L P A).Regular) (hg : k.Germs x)
    (hΓ : normalClockSize k.t k.g k.N x ≤ Γ)
    (hw : w ∈ Set.Ioc 0 1) (hmw : m ≤ w) (low : k.LowAt x w ε b.low)
    (hC : k.coefficientBudget b M L P ≤ C) :
    work (Hierarchy.lower k.N) k.lowFlux w x + k.gains w x/4 ≤
      spatialLoss m * k.plainRowCost b ε c P A B K H Γ * (plainSize k.q k.F ε k.N w x)^2 := by
  have le : c*k.g x*ε ≤ c*B := (mul_le_of_le_one_right
    (mul_pos h.central.1 h.positive).le h.transport.small).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h.transport.bound.lapse) h.central.1.le)
  exact collect_rows hd.lower (hmw.trans hw.2) (sq_nonneg _)
    le
    (mul_pos (mul_pos h.central.1 h.positive) h.transport.positive).le
    (k.remaining_eq x w) (h.signed_at hg hw) (h.back_at a hd hg hΓ hw hmw low)
    (h.ordinary_at hd hw hmw low hC) (curl_sum_at hd hΓ hw hmw h.transport.bound.lapse)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.curl_sum_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.plain_rows
