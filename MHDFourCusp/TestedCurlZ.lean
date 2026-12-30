import MHDFourCusp.TiltedTestedCurlBridge

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)

private theorem norm_sum_apply_two {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Fin 2 → V →L[ℝ] V) (u : Fin 2 → V) (P : ℝ)
    (hC : ∀ i, ‖C i‖ ≤ P) :
    ‖∑ i, C i (u i)‖ ≤ P * ∑ i, ‖u i‖ := by
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    ((C i).le_opNorm (u i)).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _)))

private theorem norm_sum_apply_twice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Fin 2 → V →L[ℝ] V) (u : Fin 2 → Fin 2 → V) (P : ℝ)
    (hP : 0 ≤ P) (hC : ∀ i, ‖C i‖ ≤ P) :
    ‖∑ i, C i (∑ j, C j (u i j))‖ ≤ P^2 * ∑ i, ∑ j, ‖u i j‖ := by
  refine (norm_sum_apply_two C _ P hC).trans ?_
  calc
    _ ≤ P * ∑ i, P * ∑ j, ‖u i j‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        norm_sum_apply_two C (u i) P hC) hP
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Absorb the state curl only after multiplication by the physical
spacing; the geometry terms carry the amplitude from the physical V. -/
theorem Z_curl_state_weighted (q : Chart) (x : Point) {ε P : ℝ}
    (hc : SmallChange.Bounds q x ε P) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hJ : 0 ≤ q.J x) (hJ1 : q.J x ≤ 1)
    (n : Fin 2 → ℝ) (k : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → Fin 2 → State) :
    let c := Top.c q x
    ‖-(c.M (∑ i, c.C i (n i • c.V))) +
      c.J • ∑ i, c.C i (∑ j, c.C j (w i j - k i j • c.V))‖ ≤
      P^3 * (ε * (∑ i, |n i|) + ε * (∑ i, ∑ j, |k i j|) +
        Real.sqrt (q.J x) * ∑ i, ∑ j, ‖w i j‖) := by
  let c := Top.c q x
  let N := ∑ i, |n i|
  let K := ∑ i, ∑ j, |k i j|
  let W := ∑ i, ∑ j, ‖w i j‖
  have hp := zero_le_one.trans hc.one
  have hNs : 0 ≤ N := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hKs : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hWs : 0 ≤ W := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hV : ‖c.V‖ ≤ P*ε := hc.V.trans (mul_le_mul_of_nonneg_left (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right he1 he) hp)
  have hn : ‖c.M (∑ i, c.C i (n i • c.V))‖ ≤ P^3 * (ε*N) := by
    refine ((c.M.le_opNorm _).trans
      (mul_le_mul hc.M (norm_sum_apply_two c.C _ P hc.C) (norm_nonneg _) hp)).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,← Finset.sum_mul]
    change P * (P * (N * ‖c.V‖)) ≤ P^3 * (ε*N)
    calc
      _ ≤ P * (P * (N * (P*ε))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hV hNs) hp) hp
      _ = _ := by ring
  have hs : (∑ i : Fin 2, ∑ j : Fin 2, ‖w i j - k i j • c.V‖) ≤ W + K * (P*ε) := by
    dsimp [W,K]
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  have hsJ : q.J x ≤ Real.sqrt (q.J x) := by
    have h := Real.sq_sqrt hJ
    have h' := Real.sqrt_le_sqrt hJ1
    rw [Real.sqrt_one] at h'
    have ht := mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg (q.J x))
    nlinarith only [h,ht]
  have hPW : P^2 ≤ P^3 := by
    calc
      P^2 = P^2 * 1 := by ring
      _ ≤ P^2 * P := mul_le_mul_of_nonneg_left hc.one (sq_nonneg P)
      _ = P^3 := by ring
  have hw : q.J x * (P^2 * W) ≤ P^3 * (Real.sqrt (q.J x) * W) := by
    calc
      _ ≤ Real.sqrt (q.J x) * (P^3 * W) :=
        mul_le_mul hsJ (mul_le_mul_of_nonneg_right hPW hWs) (by positivity) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hk : q.J x * (P^2 * (K*(P*ε))) ≤ P^3*(ε*K) := by
    calc
      _ ≤ 1 * (P^2 * (K*(P*ε))) := mul_le_mul_of_nonneg_right hJ1 (by positivity)
      _ = _ := by ring
  have hf : ‖c.J • ∑ i, c.C i (∑ j, c.C j (w i j - k i j • c.V))‖ ≤
      P^3*(ε*K) + P^3*(Real.sqrt (q.J x)*W) := by
    rw [norm_smul, Real.norm_eq_abs]
    change |q.J x| * _ ≤ _
    rw [abs_of_nonneg hJ]
    refine (mul_le_mul_of_nonneg_left
      ((norm_sum_apply_twice c.C _ P hp hc.C).trans
        (mul_le_mul_of_nonneg_left hs (sq_nonneg P))) hJ).trans ?_
    rw [mul_add,mul_add]
    exact (add_le_add hw hk).trans_eq (add_comm _ _)
  dsimp only
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add hn hf).trans_eq (by change P^3*(ε*N) + _ = P^3*(ε*N+ε*K+Real.sqrt (q.J x)*W); ring)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
