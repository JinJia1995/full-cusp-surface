import MHDFourCusp.TiltedGeometryBalance
import MHDFourCusp.EntranceSignedSingleton

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Column Column.Dir

/-- The complete explicit J derivative of the five frozen physical rows. -/
def explicitJTimeRows (c : TimeCoeff) (X : Dir (Fin 2) → TimeData) : Errors (Fin 2) State :=
  let f := explicitJTimeFine c X
  ⟨⟨c.s (X a), f.k, f.v, fun i => c.s (X (y i)) • c.V⟩, f.compat⟩

theorem explicitJTimeRows_raw_difference (c : TimeCoeff) (X : Dir (Fin 2) → TimeData) :
    let e₁ := StripNorm.rowError {c with J := 1} X
    let e₀ := StripNorm.rowError {c with J := 0} X
    explicitJTimeRows c X =
      ⟨⟨e₁.j-e₀.j, fun i => e₁.k i-e₀.k i, e₁.v-e₀.v,
        fun i => e₁.w i-e₀.w i⟩, fun i => e₁.compat i-e₀.compat i⟩ := by
  unfold explicitJTimeRows explicitJTimeFine timeFineAt
  dsimp only
  congr 1
  congr 1
  · simp only [StripNorm.rowError,Coeff.D₀,Coeff.along,Coeff.s,Coeff.C_apply,
      one_mul,zero_mul,add_zero,add_sub_cancel_left]
  · funext i
    simp only [StripNorm.rowError,Coeff.along,Coeff.s,Coeff.C_apply,
      one_smul,zero_smul,zero_add,add_zero,smul_add,Finset.sum_sub_distrib]
    abel

/-- The signed time singleton does not give a second critical term in
the geometric energy. In the spacing row the Ri sum cancels. In each
slope row the explicit J variation of w and k cancels the J V piece. -/
theorem geometric_explicit_time_source (c : TimeCoeff) (A : LocalEnergy.Form State)
    (a₀ : Fin 2 → ℝ) (u : TimeData) :
    let X := clockInput a₀ u
    GeoFlux.source c A u (explicitJTimeRows c X) =
      2 * A (Geometric.Gₐ c u) (c.J • (u.v - ∑ i, a₀ i • c.D i u.v)) +
      ∑ i, 2 * A (Geometric.Gᵢ c u i) (a₀ i • (c.M u.v + c.s u • c.R)) := by
  intro X
  have hA : X a = clockScale 0 u := rfl
  have ht : X t = u := rfl
  have hy (i : Fin 2) : X (y i) = clockScale (-(a₀ i)) u := rfl
  have hk (i : Fin 2) : c.s (X (y i)) = -(a₀ i) * c.s u := by
    rw [hy, s_clockScale]
  have hv (i : Fin 2) : (X (y i)).v = -(a₀ i) • u.v := rfl
  have h0 : c.s (X a) = 0 := by
    rw [hA,s_clockScale,zero_mul]
  rw [GeoFlux.source]
  simp only [explicitJTimeRows,timeFine_explicitJ, h0, zero_smul,sub_zero]
  have hGa :
      c.J • (c.along (fun j => (X j).v) + ∑ i, c.D i (X (y i)).v -
        ∑ i, c.s (X (y i)) • c.Ri i) + c.J • (∑ i, c.s (X (y i)) • c.Ri i) =
         c.J • (u.v - ∑ i, a₀ i • c.D i u.v) := by
    rw [← smul_add,sub_add_cancel]
    simp only [Coeff.along,ht,hA,clockScale,zero_smul,smul_zero,add_zero,hv,Coeff.C_apply,map_smul,map_neg,neg_smul,
      Finset.sum_neg_distrib,smul_zero,add_zero,sub_eq_add_neg]
  have hGi (i : Fin 2) :
      c.J • (c.s (X (y i)) • c.V) - c.s (X (y i)) • (c.R + c.J • c.V) +
        c.M (-(X (y i)).v) = a₀ i • (c.M u.v + c.s u • c.R) := by
    rw [hk,hv]
    simp only [map_neg,map_smul,neg_smul,smul_add,smul_smul]
    module
  rw [hGa]
  simp only [hGi]

/-- The geometric time singleton has one strong test and one weak
source. Its explicit spacing term therefore costs only a half power. -/
theorem geometric_explicit_time_paid
    (c : TimeCoeff) (A : LocalEnergy.Form State) (a : Fin 2 → ℝ) (u : TimeData)
    (m r P M G U V : ℝ)
    (hm : 0 < m) (hmJ : m ≤ c.J) (hJ : c.J ≤ 1)
    (hP : 0 ≤ P) (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hmetric : ∀ v w, |A v w| ≤ M * (‖v‖*‖w‖))
    (hD : ∀ i, ‖c.D i‖ ≤ P)
    (hGa : m ^ r * ‖Geometric.Gₐ c u‖ ≤ G)
    (hGi : ∀ i, m ^ r * ‖Geometric.Gᵢ c u i‖ ≤ G)
    (hU : m ^ r * (Real.sqrt c.J * ‖u.v‖) ≤ U)
    (hV : m ^ r * (Real.sqrt c.J * ‖c.M u.v + c.s u • c.R‖) ≤ V) :
    let η := ∑ i, |a i|
    m ^ (2*r) * |GeoFlux.source c A u (explicitJTimeRows c (clockInput a u))| ≤
      m ^ (-(1/2 : ℝ)) * (2*M*G*((1+P*η)*U+η*V)) := by
  intro η
  rw [geometric_explicit_time_source]
  dsimp only
  let X := c.J • (u.v - ∑ i, a i • c.D i u.v)
  let Y := c.M u.v + c.s u • c.R
  let w := m ^ r
  let d := Real.sqrt c.J
  let d₀ := Real.sqrt m
  have hw : 0 ≤ w := Real.rpow_nonneg hm.le _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd₀ : 0 ≤ d₀ := Real.sqrt_nonneg _
  have hn : 0 ≤ η := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hJF : 0 ≤ c.J := hm.le.trans hmJ
  have hX₀ : ‖u.v - ∑ i, a i • c.D i u.v‖ ≤ (1+P*η) * ‖u.v‖ := calc
    _ ≤ ‖u.v‖ + ‖∑ i, a i • c.D i u.v‖ := norm_sub_le _ _
    _ ≤ ‖u.v‖ + ∑ i, |a i| *(P*‖u.v‖) := by
      apply add_le_add_left
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((c.D i).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hD i) (norm_nonneg _))) (abs_nonneg _))
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [η]; ring
  have hX : w * (d * ‖X‖) ≤ (1+P*η)*U := calc
    _ ≤ w * (d * ((1+P*η)*‖u.v‖)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hd) hw
      change ‖c.J • _‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hJF]
      exact (mul_le_of_le_one_left (norm_nonneg _) hJ).trans hX₀
    _ = (1+P*η)*(w*(d*‖u.v‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (by positivity)
  have pair (z v : State) (B : ℝ) (hz : w*‖z‖ ≤ G) (hv : w*(d*‖v‖) ≤ B) :
      m ^ (2*r) * |2*A z v| ≤ m ^ (-(1/2 : ℝ)) * (2*M*G*B) := by
    have hv' : w*(d₀*‖v‖) ≤ B :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt hmJ) (norm_nonneg _)) hw).trans hv
    have hB : 0 ≤ B := (mul_nonneg hw (mul_nonneg hd₀ (norm_nonneg _))).trans hv'
    have ht : m ^ (2*r+1/2) * |2*A z v| ≤ 2*M*G*B := calc
      _ ≤ m ^ (2*r+1/2) * (2*(M*(‖z‖*‖v‖))) := by
        rw [abs_mul,show |(2:ℝ)| = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmetric z v) (by norm_num))
          (Real.rpow_nonneg hm.le _)
      _ = (2*M)*((w*‖z‖)*(w*(d₀*‖v‖))) := by
        dsimp only [w,d₀]
        rw [Real.sqrt_eq_rpow, show 2*r+1/2 = r+(r+1/2) by ring, Real.rpow_add hm, Real.rpow_add hm]
        ring
      _ ≤ _ := by
        rw [mul_assoc (2*M)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hz hv'
          (mul_nonneg hw (mul_nonneg hd₀ (norm_nonneg _))) hG) (by positivity)
    have hpow : m ^ (2*r) = m ^ (-(1/2 : ℝ)) * m ^ (2*r+1/2) := by
      rw [← Real.rpow_add hm]
      congr 1 <;> ring
    rw [hpow,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hm.le _)
  have hYi (i : Fin 2) : w * (d*‖a i • Y‖) ≤ |a i| *V := by
    rw [norm_smul,Real.norm_eq_abs,mul_left_comm d,mul_left_comm w]
    exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  calc
    _ ≤ m ^ (2*r) * (|2*A (Geometric.Gₐ c u) X| +
      ∑ i, |2*A (Geometric.Gᵢ c u i) (a i • Y)|) :=
      mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _))
        (Real.rpow_nonneg hm.le _)
    _ ≤ m ^ (-(1/2 : ℝ)) * (2*M*G*((1+P*η)*U)) +
      ∑ i, m ^ (-(1/2 : ℝ)) * (2*M*G*(|a i| *V)) := by
      rw [mul_add,Finset.mul_sum]
      exact add_le_add (pair _ _ _ hGa hX) (Finset.sum_le_sum fun i _ => pair _ _ _ (hGi i) (hYi i))
    _ = _ := by
      dsimp only [η]
      simp only [mul_assoc,Finset.mul_sum,Finset.sum_mul,mul_add]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.explicitJTimeRows_raw_difference
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometric_explicit_time_source

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometric_explicit_time_paid
