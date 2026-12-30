import MHDFourCusp.TestedCurlZ
import MHDFourCusp.TestedCurlYZ
import MHDFourCusp.TestedCurlWeightAssembly

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)

def curlSize (J ε : ℝ) (n : Fin 2 → ℝ) (k : Fin 2 → Fin 2 → ℝ)
    (w : Fin 2 → Fin 2 → State) : ℝ :=
  ε * (∑ i, |n i|) + ε * (∑ i, ∑ j, |k i j|) + Real.sqrt J * (∑ i, ∑ j, ‖w i j‖)

def testedCurlZ (q : Chart) (x : Point) (n : Fin 2 → ℝ)
    (k : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → Fin 2 → State) : State :=
  let c := Top.c q x
  let normal : State := -(c.M (∑ i, c.C i (n i • c.V)))
  normal + c.J • (∑ i, c.C i (∑ j, c.C j (w i j - k i j • c.V)))

def testedCurlB (q : Chart) (x : Point) (n : Fin 2 → ℝ)
    (k : Fin 2 → Fin 2 → ℝ) (i : Fin 2) : State :=
  let c := Top.c q x
  c.M (-(n i • c.V) + ∑ j, k i j • c.Ri j)

/-- The two physical pairings obey one weighted bound, with one lapse.
The weighted size of the three curls is supplied by the inverse-clock estimate. -/
theorem tested_curl_pair_from_physical_size
    (q : Chart) (F : Point → Point) (x : Point) (α : Word) (N : ℕ)
    (m ε P L Γ g A : ℝ)
    (n : Fin 2 → ℝ) (k : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → Fin 2 → State)
    (hm : 0 < m) (hmJ : m ≤ q.J (F x)) (hJ1 : q.J (F x) ≤ 1)
    (he : 0 ≤ ε) (he1 : ε ≤ 1) (hA : 0 ≤ A) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (ha : 0 < α.length) (hN : α.length ≤ N)
    (hv : q.Valid (F x)) (hc : SmallChange.Bounds q (F x) ε P)
    (hmetric : ∀ v u : State, |metric (q.U (F x)) v u| ≤ A * (‖v‖ * ‖u‖))
    (hcurl : m ^ (power α + 3/10) * curlSize (q.J (F x)) ε n k w ≤
      L * (Γ * pulledScaledSize q F ε N m x)) :
    let c := Top.c q (F x)
    let u := StripNorm.column (pulledStateJet q F α x)
    let S := pulledScaledSize q F ε N m x
    m ^ (2 * power α) * |2 * g * (metric (q.U (F x)) (c.Z u) (testedCurlZ q (F x) n k w) +
      ∑ i, metric (q.U (F x)) (Corrected.B c u i) (testedCurlB q (F x) n k i))| ≤
      14 * |g| * A * P^5 * L * Γ * m ^ (-(4/5 : ℝ)) * S^2 := by
  let p := F x
  let c := Top.c q p
  let u := StripNorm.column (pulledStateJet q F α x)
  let S := pulledScaledSize q F ε N m x
  let z := testedCurlZ q p n k w
  let b := fun i => -(n i • c.M c.V) + ∑ j, k i j • c.C j c.R
  let y := max ‖c.Y u 0‖ ‖c.Y u 1‖
  let d := curlSize (q.J p) ε n k w
  let r := m ^ (power α + 3/10)
  have hJ : 0 ≤ q.J p := hm.le.trans hmJ
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hr : 0 ≤ r := (Real.rpow_pos_of_pos hm _).le
  have hm2 : 0 ≤ m ^ (2 * power α) := (Real.rpow_pos_of_pos hm _).le
  obtain ⟨hY,hZ⟩ := scaled_word_Y_Z_test_bounds q F x α N m ε P hm he he1 hJ hJ1 ha hN hc
  have hy₀ : 0 ≤ y := (norm_nonneg _).trans (le_max_left _ _)
  have hy (i : Fin 2) : ‖c.Y u i‖ ≤ y := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hY' : m ^ power α * (Real.sqrt (q.J p) * y) ≤ 2 * P * S := by
    rcases le_total ‖c.Y u 0‖ ‖c.Y u 1‖ with h | h
    · dsimp only [y]
      rw [max_eq_right h, ← mul_assoc]
      exact hY 1
    · dsimp only [y]
      rw [max_eq_left h, ← mul_assoc]
      exact hY 0
  have hz : ‖z‖ ≤ P^3 * d := Z_curl_state_weighted q p hc he he1 hJ hJ1 n k w
  have hBn : ∑ i, ‖b i‖ ≤ P^2 * d := by
    have he' : ε^2 ≤ ε := by
      simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right he1 he
    calc
      _ ≤ ∑ i, P^2 * (ε * |n i| + ε * ∑ j, |k i j|) := by
        refine Finset.sum_le_sum fun i _ => (B_curl_size_no_Ri q p hc (n i) (k i)).trans ?_
        exact mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_right he' (abs_nonneg _)) _) (sq_nonneg P)
      _ = P^2 * (ε * (∑ i, |n i|) + ε * (∑ i, ∑ j, |k i j|)) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_add_distrib]
        simp only [Finset.mul_sum]
      _ ≤ P^2 * d := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => norm_nonneg _))) (sq_nonneg P)
  have hw (a z₀ : ℝ) (h : z₀ ≤ a*d) (haa : 0 ≤ a) : r*z₀ ≤ a*(L*(Γ*S)) := by
    calc
      _ ≤ r*(a*d) := mul_le_mul_of_nonneg_left h hr
      _ = a*(r*d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcurl haa
  have hp : 0 ≤ P := zero_le_one.trans hc.one
  have hpair := tested_curl_weight_assembly (g := g) hm hmJ hS hc.one hA hL hΓ
    (norm_nonneg (c.Z u)) hy₀ (norm_nonneg z) (Finset.sum_nonneg fun i _ => norm_nonneg (b i))
    (by rw [← mul_assoc]; exact hZ) hY' (hw _ _ hz (by positivity)) (hw _ _ hBn (sq_nonneg P))
  have hb (i : Fin 2) :
    metric (q.U p) (Corrected.B c u i) (testedCurlB q p n k i) =
      metric (q.U p) (c.Y u i) (b i) :=
    by
      simpa only [testedCurlB,b,c] using tested_B_curl_no_Ri q p hv u i (n i) (k i)
  dsimp only
  change m ^ (2*power α) * |2*g*(metric (q.U p) (c.Z u) z +
    ∑ i, metric (q.U p) (Corrected.B c u i) (testedCurlB q p n k i))| ≤ _
  simp_rw [hb]
  have hs : |∑ i, metric (q.U p) (c.Y u i) (b i)| ≤ A * (y * ∑ i, ‖b i‖) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (hmetric _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hy i) (norm_nonneg _)) hA)
  refine (mul_le_mul_of_nonneg_left ?_ hm2).trans hpair
  rw [abs_mul,abs_mul,show |(2:ℝ)| = 2 by norm_num]
  calc
    _ ≤ (2*|g|) * (A*(‖c.Z u‖*‖z‖) + A*(y*∑ i, ‖b i‖)) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hmetric _ _) hs)) (by positivity)
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
