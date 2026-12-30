import MHDFourCusp.TiltedCurlPaidTop
import MHDFourCusp.TiltedCurlPaidSum

/-!
# Normal curl in the top corrected current

Use the power and the word set of the corrected top energy.
The transverse curl remains unchanged in the signed identity.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

theorem entrance_top_normal_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (N : ℕ) (m : ℝ) :
    let I := StripNorm.topWords Index N
    let u := fun α => m ^ (2 * StripNorm.topPower 3 N none α)
    let p := affineClock t d₀ g x
    let W := entranceWordColumn q t d₀ g
    (∑ α ∈ I, u α * entranceCurlWork q t d₀ g α x) =
      (∑ α ∈ I, u α * topSideCurlRow q (W α) p (g x)) -
      (∑ α ∈ I, u α * topNormalRow q (W α) p (g x)) := by
  intro I u p W
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  rw [← mul_sub]
  exact congrArg (u α * ·) (top_curl_split q t d₀ g x α)

theorem entrance_top_normal_sums
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (N : ℕ) (m ε P A : ℝ) (hN : 0 < N)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hA : ‖Top.A q (affineClock t d₀ g x)‖ ≤ A) :
    let F := affineClock t d₀ g
    let p := F x
    let W := entranceWordColumn q t d₀ g
    let I := StripNorm.topWords Index N
    let u := fun α => m ^ (2 * StripNorm.topPower 3 N none α)
    let B := |g x| * ε * topNormalCost N P A (normalClockSize t g N x) *
      (pulledScaledSize q F ε N m x)^2
    let E := ∑ α ∈ I, u α * |topNormalRow q (W α) p (g x)|
    (∀ j₀ : ℝ, 0 < j₀ → j₀ ≤ q.J p →
      E ≤ I.card * (m ^ (-(3/10:ℝ)) * B / Real.sqrt j₀)) ∧
    E ≤ I.card * (m ^ (-(4/5:ℝ)) * B) ∧
    (N ≤ 16 → E ≤ I.card * (m ^ (-(1/2:ℝ)) * B)) := by
  intro F p W I u B E
  obtain ⟨hv,hz,hd⟩ := normal_curl_regular q t d₀ g x ht hg hgi hi hq
  have hl := normal_curl_slope_smooth t hg hi.self_of_nhds.1
  have hdiff := (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hg' : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0 := by
    filter_upwards [hdiff,h₀,hb₀,hi] with z hd' h₁ h₂ h₃
    exact ⟨hd'.differentiableAt le_rfl,h₁,h₂,h₃.1⟩
  let X := fun α => u α * |topNormalRow q (W α) p (g x)|
  have hw (α : Word) (_ : α ∈ I) : 0 ≤ X α :=
    mul_nonneg (Real.rpow_nonneg hm.le _) (abs_nonneg _)
  have he' (α : Word) (hα : α ∈ I) : Real.sqrt (q.J p) * m ^ curlShift α * X α ≤ B := by
    obtain ⟨h₁,h₂⟩ := normal_curl_top_lengths hN α hα
    have hs : StripNorm.topPower 3 N none α = power α := by
      rw [← StripNorm.mem_topWords.mp hα]
      rfl
    unfold X u
    rw [hs,← sq_weight hm.le]
    exact entrance_top_normal_weighted q t d₀ g x α N m ε P A (normalClockSize t g N x)
      ht hb hy hg' hv hi hl hz (hd α) hm he he₁ (normalClockSize_nonneg t g N x)
      hmJ hJ1 h₁ h₂ h (clock_letter_bound t g N x) hA
  obtain ⟨hout,hmin,hlow⟩ := normal_curl_sum_price I X hm hmJ hJ1 hw he'
  exact ⟨hout,hmin,fun h₁ => hlow (fun α hα =>
    Or.inl ((normal_curl_top_lengths hN α hα).2.trans h₁))⟩

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
