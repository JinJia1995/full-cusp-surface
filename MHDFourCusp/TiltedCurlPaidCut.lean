import MHDFourCusp.TiltedCurlPaidAmplitude
import MHDFourCusp.PressureCell

/-!
# Weighted cut integrals on the core and exterior

Use the same cutoff square as in the physical cell. A measurable
subset may depend on the cut. Only the exterior estimate uses a
lower bound on the spacing on that subset.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Set MeasureTheory
open PressureRows (Chart Axis D dy db)
open PressureEnergy (Box Space event)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

def curlCutMass (b : Box) (s : ℝ) (S : Set Space) (f : Point → ℝ) :=
  ∫ z in S, b.weight z * f (event s z)

theorem curlCutMass_full (b : Box) (s : ℝ) (f : Point → ℝ) :
    curlCutMass b s (Icc b.lo b.hi) f = b.mass f s := rfl

private theorem curl_cut_le {b : Box} {s L : ℝ} {S : Set Space} {f d : Point → ℝ}
    (hs : s ∈ Icc b.start b.stop) (hS : S ⊆ Icc b.lo b.hi) (hSm : MeasurableSet S)
    (hf : b.Joint f) (hd : b.Joint d)
    (h : ∀ z ∈ S, f (event s z) ≤ L * d (event s z)) :
    curlCutMass b s S f ≤ L * curlCutMass b s S d := by
  unfold curlCutMass
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((hf.integrable hs).mono_set hS)
    (Integrable.const_mul ((hd.integrable hs).mono_set hS) L) hSm
  intro z hz
  rw [mul_left_comm L]
  exact mul_le_mul_of_nonneg_left (h z hz) (sq_nonneg _)

/-- The input on a cut consists of regularity, the chart bounds,
the common geometric box and the actual multiplier plan. No
pointwise estimate of a curl is required. -/
theorem normal_curl_cut
    (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (N : ℕ) (P A : ℝ)
    {K : Set Point} (hK : IsCompact K) (hψ : ContDiff ℝ ∞ ψ)
    (h₀ : ∀ z, D dt ψ z = 0) (hb₀ : ∀ z, D db ψ z = 0)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (q : Chart) (d₀ : Point) (cut : ℝ → ℝ) (ν m : ℝ)
        {G₀ L₀ H₀ c Λ ν₀ Δ : ℝ},
      ν = ν₀/ε → LowerMatrix.Profile cut (Δ*ε^2) →
      LowerMatrix.Plan G₀ L₀ H₀ c Λ ν₀ Δ → 0 < m →
      ∀ (b : Box) (s : ℝ) (S : Set Space),
      s ∈ Icc b.start b.stop → S ⊆ Icc b.lo b.hi → MeasurableSet S →
      let g := lowerLapse ψ ε
      let F := affineClock t d₀ g
      let f := (PressureEnergy.Solution.graph q cut ν).fields
      let E := normalCurlTotal q t d₀ g cut ν N m
      let D := pulledScaledDensity q F ε N m
      b.Joint E → b.Joint D →
      (∀ z ∈ S,
        let x := event s z
        let p := F x
        let a := lowerClockSlope t g x
        x ∈ K ∧ -(1/2 : ℝ) ≤ ε * ψ x ∧ Smooth q p ∧ m ≤ q.J p ∧ q.J p ≤ 1 ∧
        SmallChange.Bounds q p ε P ∧
        (∀ j, PressureEnergy.axis (f.U p) j ≤ 2) ∧ (∀ i, |f.K p i| ≤ 1) ∧
        (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) ∧
        (∑ i, |a i| ≤ 1/4) ∧ ‖f.A p‖ ≤ A) →
      let Y := curlCutMass b s S E
      let U := C * ε^2 * curlCutMass b s S D
      Y ≤ m ^ (-(4/5:ℝ)) * U ∧
      (∀ j₀ : ℝ, 0 < j₀ → (∀ z ∈ S, j₀ ≤ q.J (F (event s z))) →
        Y ≤ m ^ (-(3/10:ℝ)) * U / Real.sqrt j₀) ∧
      (N ≤ 16 → Y ≤ m ^ (-(1/2:ℝ)) * U) := by
  obtain ⟨C,hC,hpt⟩ := normal_curl_uniform t ψ N P A hK hψ h₀ hb₀ ht hb hy hP hA hN
  refine ⟨C,hC,?_⟩
  intro ε he he₁ q d₀ cut ν m G₀ L₀ H₀ c Λ ν₀ Δ hν hcut hplan hm b s S hs hS hSm
    g F f E D hE hD hreg Y U
  have hlocal (z : Space) (hz : z ∈ S) :
      let x := event s z
      let R := C * ε^2 * D x
      E x ≤ m ^ (-(4/5:ℝ)) * R ∧
      (∀ j₀ : ℝ, 0 < j₀ → j₀ ≤ q.J (F x) → E x ≤ m ^ (-(3/10:ℝ)) * R / Real.sqrt j₀) ∧
      (N ≤ 16 → E x ≤ m ^ (-(1/2:ℝ)) * R) := by
    obtain ⟨hx,hn,hq,hj,hJ,h,haxis,hk,hside,ha,hmetric⟩ := hreg z hz
    exact hpt ε he he₁ _ hx hn q d₀ cut ν m hν hcut hplan hq hm hj hJ h haxis hk hside ha hmetric
  refine ⟨?_,?_,?_⟩
  · rw [show m ^ (-(4/5:ℝ)) * U =
        (m ^ (-(4/5:ℝ)) * (C * ε^2)) * curlCutMass b s S D by unfold U; ring]
    exact curl_cut_le hs hS hSm hE hD (fun z hz => (hlocal z hz).1.trans_eq (by ring))
  · intro j₀ hj₀ hj
    rw [show m ^ (-(3/10:ℝ)) * U / Real.sqrt j₀ =
        (m ^ (-(3/10:ℝ)) * (C * ε^2) / Real.sqrt j₀) * curlCutMass b s S D by unfold U; ring]
    exact curl_cut_le hs hS hSm hE hD (fun z hz =>
      ((hlocal z hz).2.1 j₀ hj₀ (hj z hz)).trans_eq (by ring))
  · intro hl
    rw [show m ^ (-(1/2:ℝ)) * U =
        (m ^ (-(1/2:ℝ)) * (C * ε^2)) * curlCutMass b s S D by unfold U; ring]
    exact curl_cut_le hs hS hSm hE hD (fun z hz => ((hlocal z hz).2.2 hl).trans_eq (by ring))

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
