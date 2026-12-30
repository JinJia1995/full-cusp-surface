import MHDFourCusp.TiltedRawRateEntryScale

/-! The entry comparison yields a lower compression rate on the
actual fixed-cut minimum. The same label at the entrance is allowed
to be nonminimizing. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set
open PressureRows (Chart D db dy Axis)
open PressureEnergy (Box event Space)
open Divergence (dt)

theorem actual_active_rate_entry_gain (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (b : Box) (s : ℝ) (z : Cell b)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g (event s z))
    (h0 : D dt g (event s z) = 0) (hgb : D db g (event s z) = 0)
    (hn : g (event s z) ≠ 0) (hρ : clockSlopeFactor q t d₀ g (event s z) ≠ 0)
    (h : PressureWord.Smooth q (affineClock t d₀ g (event s z)))
    (hper : ∀ i : Axis, Function.Periodic (q.J ∘ affineClock t d₀ g) (b.shift i))
    (hlo : b.lo 0 < (z : Space) 0) (hhi : (z : Space) 0 < b.hi 0)
    (hmin : ∀ y : Cell b, cutLevel b (q.J ∘ affineClock t d₀ g) s z ≤
      cutLevel b (q.J ∘ affineClock t d₀ g) s y)
    {ε A D₀ R S H G k : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1)
    (hA : 0 ≤ A) (hD₀ : 0 ≤ D₀) (hR : 0 ≤ R) (hS : 0 ≤ S) (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hbranch : k ≤ affineBranchRate q t d₀ g (event s z))
    (hlapse : |g (event s z)/clockSlopeFactor q t d₀ g (event s z)| ≤ G)
    (hQ₀ : q.Valid (affineClock t d₀ g (event b.start z)))
    (hJ₀ : q.J (affineClock t d₀ g (event b.start z)) ≤ A*ε^48)
    (hreg₀ : let p₀ := affineClock t d₀ g (event b.start z)
      |D db (fun y => (q.frame y).σ) p₀ - (q.frame p₀).ΛU (q.frame p₀).V| ≤ R)
    (hsig₀ : |(q.frame (affineClock t d₀ g (event b.start z))).σ| ≤ S)
    (hgrad₀ : let p₀ := affineClock t d₀ g (event b.start z)
      |D db q.J p₀| ≤ H*Real.sqrt (q.J p₀))
    (hd : |rawRateNumerator q (affineClock t d₀ g (event s z)) -
      rawRateNumerator q (affineClock t d₀ g (event b.start z))| ≤ D₀*ε^48) :
    k-G*(D₀+R*A+H*S*Real.sqrt A)*ε^24 ≤ -(D dt (q.J ∘ affineClock t d₀ g) (event s z)) := by
  have hrate := affine_active_rate_raw q t d₀ g b s z ht hb hy hg h0 hgb hn hρ h
    hper hlo hhi hmin
  exact active_rate_entry_power q (affineClock t d₀ g (event s z))
    (affineClock t d₀ g (event b.start z)) hQ₀ he he₁ hA hD₀ hR hS hH hG
    hJ₀ hreg₀ hsig₀ hgrad₀ hd hbranch hlapse hrate

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.actual_active_rate_entry_gain
