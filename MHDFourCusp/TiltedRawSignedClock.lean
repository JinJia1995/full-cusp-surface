import MHDFourCusp.TiltedRawAllRates

/-! Feed the signed energy with a compression clock built from raw
rate errors. The lower and upper leading branch constants are kept
separate, and the regular errors are never put into their ratio. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set
open PressureRows (Chart D Axis db dy)
open PressureEnergy (Box event)
open Divergence (dt)

theorem affine_raw_rate_error (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (hρ : clockSlopeFactor q t d₀ g x ≠ 0)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (G δ K B S : ℝ) (hG : 0 ≤ G)
    (hratio : |g x/clockSlopeFactor q t d₀ g x| ≤ G)
    (hnum : let p := affineClock t d₀ g x
      |rawRateNumerator q p| ≤ δ+K*Real.sqrt (q.J p)+S*q.J p)
    (hgrad : let F := affineClock t d₀ g
      |∑ i : Axis, (q.frame (F x)).d i * D (dy i) (q.J ∘ F) x| ≤
        B*Real.sqrt (q.J (F x))) :
    let J := q.J ∘ affineClock t d₀ g
    |-(D dt J x) - affineBranchRate q t d₀ g x| ≤
      G*δ+(G*(K+B))*Real.sqrt (J x)+(G*S)*J x := by
  dsimp only at hnum hgrad ⊢
  have hraw := affine_rate_raw_all_labels q t d₀ g x ht hb hy hg h0 hgb hn hρ h
  dsimp only at hraw
  rw [hraw,add_sub_cancel_left,abs_mul]
  refine (mul_le_mul hratio ((abs_sub _ _).trans (add_le_add hnum hgrad))
    (abs_nonneg _) hG).trans_eq ?_
  simp only [Function.comp_apply]
  ring

/-- Allow an independently paid raw error on the two sides of the
rate. Its critical part is included only in the two leading constants.
The negative rate has no critical cost. -/
theorem raw_cut_clock_and_signed_rates (b : Box) (J : Point → ℝ) (branch : Point → ℝ)
    {a km kp L S room c δ : ℝ} (ha : a < b.start)
    (hC : ∀ s ∈ Icc a b.stop, ∀ z : Cell b, ContDiffAt ℝ 1 J (event s z))
    (hJ : ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, 0 < J (event s z))
    (hk : 0 < km) (hkp : 0 ≤ kp) (hL : 0 ≤ L) (hS : 0 ≤ S) (hc : 0 < c)
    (hcap : c + S*room + L*Real.sqrt room ≤ km)
    (hentry : cutMinimum b J b.start < room) (hinit : cutMinimum b J b.start ≤ 1)
    (hbranch : ∀ s ∈ Ico b.start b.stop, ∀ z : Cell b,
      km+δ ≤ branch (event s z) ∧ branch (event s z) ≤ kp-δ)
    (herror : ∀ s ∈ Ico b.start b.stop, ∀ z : Cell b,
      let x := event s z
      |-(D dt J x)-branch x| ≤ δ+L*Real.sqrt (J x)+S*J x) :
    let m := cutMinimum b J
    Time.Clock m b.start b.stop c ∧
      ∀ s ∈ Ico b.start b.stop, ∃ ν,
        HasDerivWithinAt m ν (Ici s) s ∧ ν ≤ -c ∧
        ∀ z : Cell b,
          (max 0 (-D dt J (event s z)) / J (event s z) ≤
            (kp/km)*(-ν/m s) + ((1+kp/km)*L)/Real.sqrt (m s) + S*(1+kp/km)) ∧
          max 0 (D dt J (event s z)) / J (event s z) ≤ L/Real.sqrt (m s)+S := by
  let m := cutMinimum b J
  obtain ⟨F,R,w,he⟩ := cutSpacingSlab b J ha hC
  have hp (s : ℝ) (hs : s ∈ Icc b.start b.stop) (z : Cell b) : 0 < F s z := by
    rw [(he s hs z).1]; exact hJ s hs z
  have hpoint (s : ℝ) (hs : s ∈ Ico b.start b.stop) (z : Cell b) :
      km - (L*Real.sqrt (F s z)+S*F s z) ≤ -R s z ∧
      -R s z ≤ kp+L*Real.sqrt (F s z)+S*F s z := by
    obtain ⟨hbl,hbu⟩ := hbranch s hs z
    obtain ⟨hl,hu⟩ := abs_le.mp (herror s hs z)
    rw [(he s (Ico_subset_Icc_self hs) z).1,(he s (Ico_subset_Icc_self hs) z).2]
    exact ⟨by linarith only [hbl,hl],by linarith only [hbu,hu]⟩
  have hactive (s : ℝ) (hs : s ∈ Ico b.start b.stop) (z : Cell b)
      (hz : F s z = m s) : km ≤ -R s z+S*m s+L*Real.sqrt (m s) := by
    have hh := (hpoint s hs z).1
    rw [hz] at hh
    linarith only [hh]
  obtain ⟨hclock,_⟩ := clockOfActiveRate w b.time hc hS hL hcap hentry hinit hp
    (fun s hs _ z hz => hactive s hs z hz)
  refine ⟨hclock,?_⟩
  intro s hs
  obtain ⟨z,hz,_,hν⟩ := Spacing.minimum_right_derivative w hs
  obtain ⟨ν,hν',hνc⟩ := hclock.falls s hs
  have eq : ν = R s z :=
    (hν'.derivWithin (uniqueDiffOn_Ici s s left_mem_Ici)).symm.trans
      (hν.derivWithin (uniqueDiffOn_Ici s s left_mem_Ici))
  refine ⟨R s z,hν,eq ▸ hνc,?_⟩
  intro y
  have hmin : m s ≤ F s y := (w.least s (Ico_subset_Icc_self hs)).2 ⟨y,rfl⟩
  have ha' := hactive s hs z hz
  obtain ⟨hl,hu⟩ := hpoint s hs y
  have hx : R s y ≤ L*Real.sqrt (F s y)+S*F s y := by linarith only [hl,hk]
  have hμ := hclock.pos s (Ico_subset_Icc_self hs)
  have hi := criticalWeakRateAtRight hμ hmin hk hkp (show 0 ≤ (0:ℝ) by norm_num) hS hL ha'
    (by simpa only [zero_add] using hu)
  have lo := noncompressiveRateAtRight hμ hmin hL hS hx
  rw [←(he s (Ico_subset_Icc_self hs) y).1,←(he s (Ico_subset_Icc_self hs) y).2]
  exact ⟨by simpa only [zero_add] using hi,lo⟩

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.affine_raw_rate_error
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_cut_clock_and_signed_rates
