import MHDFourCusp.TiltedCurlPaidTopSum
import MHDFourCusp.TiltedCurlPaidPlan

/-!
# The two physical tests of the normal curl

Lower words use the inverse clock in the corrected multiplier.
Top words instead use the corrected B component. Both contributions
are subtracted in the signed equations. The absolute sum below
majorizes both contributions with their own weights.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col Fields)
open Recovery.Product
open scoped ContDiff

def normalCurlTotal (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m : ℝ) (x : Point) :=
  let p := affineClock t d₀ g x
  let G := PressureEnergy.Solution.graph q cut ν
  let W := entranceWordColumn q t d₀ g
  let a := lowerClockSlope t g x
  (∑ α ∈ Hierarchy.lower N, (m ^ power α)^2 * |curlRow G (W α) p a (g x)|) +
    ∑ α ∈ StripNorm.topWords Index N,
      m ^ (2 * StripNorm.topPower 3 N none α) * |topNormalRow q (W α) p (g x)|

theorem normalCurlTotal_nonneg (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m : ℝ) (x : Point)
    (hm : 0 ≤ m) : 0 ≤ normalCurlTotal q t d₀ g cut ν N m x :=
  add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg hm _) (abs_nonneg _))

theorem normal_curl_signed (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m : ℝ) (x : Point)
    (hm : 0 ≤ m) (B : Word → ℝ) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g
    let a := lowerClockSlope t g x
    let I := Hierarchy.lower N
    let T := StripNorm.topWords Index N
    let u := fun α => m ^ power α
    let v := fun α => m ^ (2 * StripNorm.topPower 3 N none α)
    (∑ α ∈ I, (u α)^2 * (B α + rowRemainder G (W α) p a (g x))) +
      (∑ α ∈ T, v α * entranceCurlWork q t d₀ g α x) ≤
    (∑ α ∈ I, (u α)^2 * (B α + nativeRow G (W α) p a (g x))) +
      (∑ α ∈ T, v α * topSideCurlRow q (W α) p (g x)) +
      normalCurlTotal q t d₀ g cut ν N m x := by
  intro p G W a I T u v
  have htop : (∑ α ∈ T, v α * entranceCurlWork q t d₀ g α x) ≤
      (∑ α ∈ T, v α * topSideCurlRow q (W α) p (g x)) +
      (∑ α ∈ T, v α * |topNormalRow q (W α) p (g x)|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun α _ => ?_)
    have hid : entranceCurlWork q t d₀ g α x = topSideCurlRow q (W α) p (g x) -
        topNormalRow q (W α) p (g x) := top_curl_split q t d₀ g x α
    rw [← mul_add, hid, sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (neg_le_abs _)) (Real.rpow_nonneg hm _)
  have hlow := rowRemainder_curl_signed G W p a (g x) I u B
  refine (add_le_add hlow htop).trans_eq ?_
  exact add_add_add_comm _ _ _ _

def normalCurlFactor (N : ℕ) (P A : ℝ) :=
  (Hierarchy.lower N).card * normalCurlCost N P A 1 +
    (StripNorm.topWords Index N).card * topNormalCost N P A 1

theorem normalCurlFactor_nonneg (N : ℕ) {P A : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A) :
    0 ≤ normalCurlFactor N P A := by
  unfold normalCurlFactor normalCurlCost topNormalCost curlColumnCost
  positivity

theorem normal_curl_total
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m ε P A : ℝ) (hN : 0 < N)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P) :
    let F := affineClock t d₀ g
    let p := F x
    let f := (PressureEnergy.Solution.graph q cut ν).fields
    let a := lowerClockSlope t g x
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    ‖f.A p‖ ≤ A →
    let B := |g x| * ε * normalClockSize t g N x * normalCurlFactor N P A *
      (pulledScaledSize q F ε N m x)^2
    let E := normalCurlTotal q t d₀ g cut ν N m x
    (∀ j₀ : ℝ, 0 < j₀ → j₀ ≤ q.J p → E ≤ m ^ (-(3/10:ℝ)) * B / Real.sqrt j₀) ∧
    E ≤ m ^ (-(4/5:ℝ)) * B ∧
    (N ≤ 16 → E ≤ m ^ (-(1/2:ℝ)) * B) := by
  intro F p f a hs ha hmult hA B E
  obtain ⟨h₁,h₂,h₃⟩ := entrance_curl_sums q t d₀ g cut ν x N m ε P A (Hierarchy.lower N)
    ht hb hy hg hgi hi h₀ hb₀ hq hm he he₁ hmJ hJ1 (normal_curl_lower_lengths N)
    h hs ha hmult hA
  obtain ⟨k₁,k₂,k₃⟩ := entrance_top_normal_sums q t d₀ g x N m ε P A hN ht hb hy
    hg hgi hi h₀ hb₀ hq hm he he₁ hmJ hJ1 h hA
  refine ⟨?_,?_,?_⟩
  · intro j₀ hj₀ hj
    refine (add_le_add (h₁ j₀ hj₀ hj) (k₁ j₀ hj₀ hj)).trans_eq ?_
    unfold B normalCurlFactor normalCurlCost topNormalCost
    ring
  · refine (add_le_add h₂ k₂).trans_eq ?_
    unfold B normalCurlFactor normalCurlCost topNormalCost
    ring
  · intro hlen
    have hl (α : Word) (hα : α ∈ Hierarchy.lower N) : α.length ≤ 16 ∨ degree α ≤ 189/10 :=
      Or.inl ((normal_curl_lower_lengths N α hα).2.trans hlen)
    refine (add_le_add (h₃ hl) (k₃ hlen)).trans_eq ?_
    unfold B normalCurlFactor normalCurlCost topNormalCost
    ring

/-- At order zero the commutator is empty. Neither the scaled
energy nor the multiplier inequalities are needed in this case. -/
theorem normal_curl_zero_order
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (m : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g []
    let a := lowerClockSlope t g x
    curlRow G W p a (g x) = 0 ∧ topNormalRow q W p (g x) = 0 ∧
      normalCurlTotal q t d₀ g cut ν 0 m x = 0 := by
  intro p G W a
  obtain ⟨hv,hz,hd⟩ := normal_curl_regular q t d₀ g x ht hg hgi hi hq
  have hdiff := (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hg' : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0 := by
    filter_upwards [hdiff,h₀,hb₀,hi] with z hd' h₁ h₂ h₃
    exact ⟨hd'.differentiableAt le_rfl,h₁,h₂,h₃.1⟩
  have hX : normalCurl (Graph.diff W p) = 0 := by
    funext i
    refine (entrance_normal_curl_eq q t d₀ g x [] i ht hb hy hg' hv hi
      (normal_curl_slope_smooth t hg hi.self_of_nhds.1 i) hz (hd [])).trans ?_
    change -(0:ℝ) = 0
    exact neg_zero
  have hn : curlRow G W p a (g x) = 0 := by simp [curlRow,lowerNonJCurl,hX]
  have ht' : topNormalRow q W p (g x) = 0 := by simp [topNormalRow,lowerNonJCurl,hX]
  refine ⟨hn,ht',?_⟩
  have hlow : Hierarchy.lower 0 = ∅ := by ext α; simp [Hierarchy.lower]
  have htop : StripNorm.topWords Index 0 = {[]} := by ext α; simp
  simp only [normalCurlTotal,hlow,htop,Finset.sum_empty,Finset.sum_singleton,zero_add]
  rw [show topNormalRow q (entranceWordColumn q t d₀ g []) (affineClock t d₀ g x) (g x) = 0
    from ht',abs_zero,mul_zero]

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
