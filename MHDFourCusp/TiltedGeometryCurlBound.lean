import MHDFourCusp.TiltedGeometricMass

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart)
open PressureEnergy (Col Graph)
open Recovery.Product
open Geometric (Gₐ Gᵢ)

/-- Both geometric test columns are strong. The curl contribution in
their exact balance therefore spends only the three-tenths clock loss. -/
theorem geometric_curl_work_weighted (q : Chart) (H : Point → Col) (p : Point)
    (r m ε P A C B : ℝ) (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) (hv : q.Valid p)
    (hc : SmallChange.Bounds q p ε P)
    (hmetric : ∀ v u : State, |metric (q.U p) v u| ≤ A*(‖v‖*‖u‖))
    (hG₀ : m ^ r * ‖Gₐ (c q p) (H p)‖ ≤ C)
    (hG : ∀ i, m ^ r * ‖Gᵢ (c q p) (H p) i‖ ≤ C)
    (hCurl : let X := Graph.diff H p
      m ^ (r+3/10) * (ε * (∑ i, |normalCurl X i|) +
        ε * (∑ i, ∑ j, |transverseCurlK X i j|)) ≤ B) :
    m ^ (2*r) * |geometricCurlWork q H p| ≤
      m ^ (-(3/10 : ℝ)) * (4*A*P^2*C*B) := by
  let c₀ := c q p
  let X := Graph.diff H p
  let n := normalCurl X
  let k := transverseCurlK X
  let U := ∑ i, n i • c₀.C i c₀.R
  let V := testedCurlB q p n k
  let E := ε * (∑ i, |n i|) + ε * ∑ i, ∑ j, |k i j|
  let w := m ^ r
  let w' := m ^ (r+3/10)
  have hp : 0 ≤ P := zero_le_one.trans hc.one
  have hN : 0 ≤ ε * (∑ i, |n i|) :=
    mul_nonneg he (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hK : 0 ≤ ε * ∑ i, ∑ j, |k i j| :=
    mul_nonneg he (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hVu (i) : ‖c₀.C i c₀.R‖ ≤ P*(P*ε) :=
    ((c₀.C i).le_opNorm c₀.R).trans (mul_le_mul (hc.C i) hc.R (norm_nonneg _) hp)
  have hU : ‖U‖ ≤ P^2 * (ε * ∑ i, |n i|) := calc
    _ ≤ ∑ i, |n i| * (P*(P*ε)) := (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun i _ => by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hVu i) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring
  have hV (i) : ‖V i‖ ≤ P^2 * (ε*|n i| + ε*∑ j, |k i j|) := by
    have hmatch := (tested_curl_vectors_eq q p X).2 i
    change V i = c₀.M (-(n i • c₀.V) + ∑ j, k i j • c₀.Ri j) at hmatch
    rw [hmatch]
    have he' : ε^2 ≤ ε := by
      simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right he₁ he
    have hcv := B_curl_size_no_Ri q p hc (n i) (k i)
    have hr (j : Fin 2) : c₀.M (c₀.Ri j) = c₀.C j c₀.R := (hv.slope j).2
    rw [map_add,map_neg,map_smul,map_sum]
    simp_rw [map_smul,hr]
    exact hcv.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right he' (abs_nonneg _)) _) (sq_nonneg P))
  have hTotal : ‖U‖ + ∑ i, ‖V i‖ ≤ 2*P^2*E := calc
    _ ≤ P^2 * (ε * ∑ i, |n i|) + ∑ i, P^2*(ε*|n i|+ε*∑ j, |k i j|) :=
      add_le_add hU (Finset.sum_le_sum fun i _ => hV i)
    _ = P^2 * (ε * ∑ i, |n i|) + P^2*E := by
      simp only [E,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    _ ≤ _ := by dsimp [E]; nlinarith only [mul_nonneg (sq_nonneg P) hK]
  have hwt : w' * (‖U‖ + ∑ i, ‖V i‖) ≤ 2*P^2*B := calc
    _ ≤ w'*(2*P^2*E) := mul_le_mul_of_nonneg_left hTotal (Real.rpow_nonneg hm.le _)
    _ = (2*P^2)*(w'*E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hCurl (by positivity)
  have hw : 0 ≤ w := Real.rpow_nonneg hm.le _
  have hz : 0 ≤ w' := Real.rpow_nonneg hm.le _
  have hmixed (u y : State) (hh : w*‖u‖ ≤ C) :
      (w*w') * |2 * Top.A q p u y| ≤ (2*A*C) * (w'*‖y‖) := by
    rw [abs_mul,show |(2:ℝ)| = 2 by norm_num]
    calc
      _ ≤ (w*w') * (2 * (A*(‖u‖*‖y‖))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hmetric u y) (by norm_num)) (mul_nonneg hw hz)
      _ = (2*A) * ((w*‖u‖)*(w'*‖y‖)) := by ring
      _ ≤ _ := by
        rw [mul_assoc (2*A) C (w'*‖y‖)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hh (mul_nonneg hz (norm_nonneg y))) (by positivity)
  have hmain : (w*w') * |geometricCurlWork q H p| ≤ 4*A*P^2*C*B := calc
    _ ≤ (w*w') * (|2*Top.A q p (Gₐ c₀ (H p)) U| + ∑ i, |2*Top.A q p (Gᵢ c₀ (H p) i) (V i)|) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hw hz)
      exact (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ (2*A*C)*(w'*‖U‖) + ∑ i, (2*A*C)*(w'*‖V i‖) := by
      rw [mul_add,Finset.mul_sum]
      exact add_le_add (hmixed _ _ hG₀) (Finset.sum_le_sum fun i _ => hmixed _ _ (hG i))
    _ = (2*A*C)*(w'*(‖U‖+∑ i, ‖V i‖)) := by
      simp only [mul_add,Finset.mul_sum]
    _ ≤ (2*A*C)*(2*P^2*B) := mul_le_mul_of_nonneg_left hwt (by positivity)
    _ = _ := by ring
  have hpow : m ^ (2*r) = m ^ (-(3/10 : ℝ)) * (w*w') := by
    dsimp only [w,w']
    rw [← Real.rpow_add hm,← Real.rpow_add hm]
    congr 1 <;> ring
  rw [hpow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg hm.le _)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.geometric_curl_work_weighted
