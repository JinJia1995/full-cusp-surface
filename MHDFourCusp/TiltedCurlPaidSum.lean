import MHDFourCusp.TiltedCurlPaidEstimate
import MHDFourCusp.TiltedCurlPaidSmooth

/-!
# Core and exterior estimates for the normal-curl term

The row in the lower divergence is nativeRow minus curlRow. This
file pays for that signed subtraction in absolute value. The factor
J^(-1/2) can be kept locally, bounded by a fixed exterior spacing, or
replaced by m^(-1/2) on the whole slab. Only the third choice costs
one half-power of the minimum.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col)
open Recovery.Product
open scoped ContDiff

theorem rowRemainder_curl_signed (G : Graph) (W : Word → Point → Col) (p : Point)
    (a : Axis → ℝ) (g : ℝ) (I : Finset Word) (u B : Word → ℝ) :
    (∑ α ∈ I, (u α)^2 * (B α + rowRemainder G (W α) p a g)) ≤
      (∑ α ∈ I, (u α)^2 * (B α + nativeRow G (W α) p a g)) +
      (∑ α ∈ I, (u α)^2 * |curlRow G (W α) p a g|) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun α _ => ?_)
  rw [rowRemainder_eq, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← add_sub_assoc, sub_eq_add_neg]
  exact add_le_add le_rfl (neg_le_abs _)

theorem normal_curl_lower_lengths (N : ℕ) (α : Word) (h : α ∈ Hierarchy.lower N) :
    0 < α.length ∧ α.length ≤ N := by
  obtain ⟨hne,hα⟩ := Finset.mem_erase.mp h
  exact ⟨List.length_pos_iff.mpr hne,(StripNorm.mem_lowWords.mp hα).le⟩

theorem normal_curl_top_lengths {N : ℕ} (hN : 0 < N) (α : Word)
    (h : α ∈ StripNorm.topWords Index N) : 0 < α.length ∧ α.length ≤ N := by
  rw [StripNorm.mem_topWords.mp h]
  exact ⟨hN,le_rfl⟩

/-- No distinction of order is needed for the algebraic price.
The finite sum may be restricted to any collection of positive words. -/
theorem normal_curl_sum_price (I : Finset Word) (X : Word → ℝ) {m J B : ℝ}
    (hm : 0 < m) (hj : m ≤ J) (hJ : J ≤ 1) (hw : ∀ α ∈ I, 0 ≤ X α)
    (he : ∀ α ∈ I, Real.sqrt J * m ^ curlShift α * X α ≤ B) :
    let E := ∑ α ∈ I, X α
    (∀ j₀ : ℝ, 0 < j₀ → j₀ ≤ J →
      E ≤ I.card * (m ^ (-(3/10:ℝ)) * B / Real.sqrt j₀)) ∧
    E ≤ I.card * (m ^ (-(4/5:ℝ)) * B) ∧
    ((∀ α ∈ I, α.length ≤ 16 ∨ degree α ≤ 189/10) →
      E ≤ I.card * (m ^ (-(1/2:ℝ)) * B)) := by
  intro E
  have hsum {C : ℝ} (h : ∀ α ∈ I, X α ≤ C) : E ≤ I.card * C :=
    (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
  refine ⟨?_,?_,?_⟩
  · intro j₀ h₀ h₁
    exact hsum fun α hα => normal_curl_price hm (hj.trans hJ) h₀ h₁
      (curlShift_le α) (hw α hα) (he α hα)
  · apply hsum
    intro α hα
    have h := normal_curl_price_minimum hm (hj.trans hJ) hj (curlShift_le α)
      (hw α hα) (he α hα)
    rwa [show -(3/10:ℝ)-1/2 = -(4/5:ℝ) by norm_num] at h
  · intro hl
    apply hsum
    intro α hα
    have hs : curlShift α ≤ 0 := le_of_eq (if_pos (hl α hα))
    have h := normal_curl_price_minimum hm (hj.trans hJ) hj hs (hw α hα) (he α hα)
    rwa [show -(0:ℝ)-1/2 = -(1/2:ℝ) by norm_num] at h

/-- For the actual pressure column one uses this with I = Hierarchy.lower N.
The estimate also holds for these same tests at order N. The corrected
top energy has its own tests and is not identified with this lower row. -/
theorem entrance_curl_sums
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m ε P A : ℝ) (I : Finset Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x)) (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hI : ∀ α ∈ I, 0 < α.length ∧ α.length ≤ N)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g
    let f := G.fields
    let a := lowerClockSlope t g x
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    ‖f.A p‖ ≤ A →
    let B := |g x| * ε * normalCurlCost N P A (normalClockSize t g N x) *
      (pulledScaledSize q F ε N m x)^2
    let E := ∑ α ∈ I, (m ^ power α)^2 * |curlRow G (W α) p a (g x)|
    (∀ j₀ : ℝ, 0 < j₀ → j₀ ≤ q.J p →
      E ≤ I.card * (m ^ (-(3/10:ℝ)) * B / Real.sqrt j₀)) ∧
    E ≤ I.card * (m ^ (-(4/5:ℝ)) * B) ∧
    ((∀ α ∈ I, α.length ≤ 16 ∨ degree α ≤ 189/10) →
      E ≤ I.card * (m ^ (-(1/2:ℝ)) * B)) := by
  intro F p G W f a hs ha hmul hA B E
  obtain ⟨hv,hz,hd⟩ := normal_curl_regular q t d₀ g x ht hg hgi hi hq
  have hl := normal_curl_slope_smooth t hg hi.self_of_nhds.1
  have hdiff := (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hg' : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0 := by
    filter_upwards [hdiff,h₀,hb₀,hi] with z hd' h₁ h₂ h₃
    exact ⟨hd'.differentiableAt le_rfl,h₁,h₂,h₃.1⟩
  refine normal_curl_sum_price I (fun α => (m ^ power α)^2 * |curlRow G (W α) p a (g x)|)
    (B := B) hm hmJ hJ1 (fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) ?_
  intro α hα
  exact entrance_curl_weighted q t d₀ g cut ν x α N m ε P (normalClockSize t g N x)
    ht hb hy hg' hv hi hl hz (hd α) hm he he₁ (normalClockSize_nonneg t g N x)
    hmJ hJ1 (hI α hα).2 h (clock_letter_bound t g N x) (hI α hα).1 A hs ha hmul hA

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
