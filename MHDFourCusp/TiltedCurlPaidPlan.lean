import MHDFourCusp.TiltedCurlPaidSum
import MHDFourCusp.LowerMatrixPlan

/-!
# Removing the normal curl from the signed lower inequality

The same multiplier plan works on and off the central interval.
Its smallness condition is used only for the norm of the test.
The background is arbitrary and is carried through without a bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open PressureEnergy (Graph Col Fields)
open Recovery.Product
open scoped ContDiff

/-- The multiplier plan controls the norm of the test on the whole strip. -/
theorem normal_curl_multiplier (q : Chart) (p : Point) (cut : ℝ → ℝ) (ν : ℝ)
    {G₀ L₀ H₀ c Λ ν₀ Δ ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1)
    (hv : q.Valid p) (hν : ν = ν₀/ε) (hcut : LowerMatrix.Profile cut (Δ*ε^2))
    (hplan : LowerMatrix.Plan G₀ L₀ H₀ c Λ ν₀ Δ) :
    let f := (PressureEnergy.Solution.graph q cut ν).fields
    (∀ j, PressureEnergy.axis (f.U p) j ≤ 2) → (∀ i, |f.K p i| ≤ 1) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 := by
  intro f haxis hk
  let z := (q.frame p).R
  have hz : z ≠ 0 := by
    intro hzero
    have hn := hv.base.normalized
    change (q.frame p).ℓ z = 1 at hn
    rw [hzero,map_zero] at hn
    norm_num at hn
  have hn : f.M p z = 0 := hv.base.eigen
  have hν' : f.ν = ν₀/ε := hν
  rw [Fields.m, hν']
  exact PressureEnergy.small_cutoff hv.ambient haxis hk hz hn
    (div_pos hplan.strength he).le (hcut.bound _) (hplan.scale_small he he₁)

theorem entrance_lower_curl_plan
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ) (B : Word → ℝ)
    {G₀ L₀ H₀ c Λ A P ν₀ Δ ε : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ j : Axis, t (dy j) = 0)
    (hg : ContDiffAt ℝ ∞ g x)
    (hgi : DifferentiableAt ℝ g (clockChange t dt g x))
    (hi : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (h₀ : ∀ᶠ z in 𝓝 x, D dt g z = 0) (hb₀ : ∀ᶠ z in 𝓝 x, D db g z = 0)
    (hq : Smooth q (affineClock t d₀ g x))
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hν : ν = ν₀/ε) (hcut : LowerMatrix.Profile cut (Δ*ε^2))
    (hplan : LowerMatrix.Plan G₀ L₀ H₀ c Λ ν₀ Δ) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let a := lowerClockSlope t g x
    let I := Hierarchy.lower N
    let W := entranceWordColumn q t d₀ g
    let u := fun α => m ^ power α
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    (∀ j, PressureEnergy.axis (f.U p) j ≤ 2) →
    (∀ i, |f.K p i| ≤ 1) →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) → ‖f.A p‖ ≤ A →
    let C := |g x| * ε * normalCurlCost N P A (normalClockSize t g N x) *
      (pulledScaledSize q F ε N m x)^2
    let R := ∑ α ∈ I, (u α)^2 * (B α + rowRemainder G (W α) p a (g x))
    let U := ∑ α ∈ I, (u α)^2 * (B α + nativeRow G (W α) p a (g x))
    R ≤ U + I.card * (m ^ (-(4/5:ℝ)) * C) ∧
    (∀ j₀ : ℝ, 0 < j₀ → j₀ ≤ q.J p →
      R ≤ U + I.card * (m ^ (-(3/10:ℝ)) * C / Real.sqrt j₀)) ∧
    (N ≤ 17 → R ≤ U + I.card * (m ^ (-(1/2:ℝ)) * C)) := by
  intro F p G f a I W u hm hj hJ haxis hk hs ha hA C R U
  have hmult := normal_curl_multiplier q p cut ν he he₁ hq.valid hν hcut hplan haxis hk
  obtain ⟨hout,hmin,hlow⟩ := entrance_curl_sums q t d₀ g cut ν x N m ε P A I
    ht hb hy hg hgi hi h₀ hb₀ hq hm he.le he₁ hj hJ (normal_curl_lower_lengths N)
    h hs ha hmult hA
  have hsplit := rowRemainder_curl_signed G W p a (g x) I u B
  refine ⟨hsplit.trans (add_le_add le_rfl hmin),?_,?_⟩
  · intro j₀ h₁ h₂
    exact hsplit.trans (add_le_add le_rfl (hout j₀ h₁ h₂))
  · intro hN
    refine hsplit.trans (add_le_add le_rfl (hlow ?_))
    intro α hα
    have hlen : α.length < N := StripNorm.mem_lowWords.mp (Finset.mem_erase.mp hα).2
    exact Or.inl (by omega)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
