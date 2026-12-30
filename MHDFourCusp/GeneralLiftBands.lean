import MHDFourCusp.GeneralLiftGraph

/-!
# Fixed physical bands around the corrected centers

The displacement of a ray of label a relative to a+c t is uniformly
bounded on the long interval. A foreign family has speed differing
by more than 3/4. At large physical times the label of that family
cannot remain in the principal interval at a moved point of the roof.
-/

set_option autoImplicit false
set_option maxHeartbeats 560000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile Background X α event)
open PlaneFlow (Below)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D L A s : ℝ}

theorem displacement_bound (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D*17 < A) (ht : 4*A < s) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Patch (b p) (φ p) ε T U → ∀ z, Below T z → z.1 ≤ L/ε → ∀ i,
        |z.2 - (α U i z + c (b p) i*z.1)| ≤ C := by
  obtain ⟨r,hr,hk,hv,hz,hK⟩ := convex_tube
  let K := Metric.cthickening r (background '' fields)
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  have hbk (p) : background (b p) ∈ K :=
    hK _ (hb p) (Metric.mem_closedBall_self hr.le)
  obtain ⟨M,hM,lip⟩ := speed_cost hk hv ho
  obtain ⟨B,hB,prior⟩ := regular_estimates hb hc h hf hd hs 0 (by decide : 2 ≤ 3)
    (A := A) (by norm_num; exact ha) ht hl
  refine ⟨M*B*L,by positivity,?_⟩
  filter_upwards [prior,capped_background hb hc h hf hd hs hk hz hr hK hl,
    self_mem_nhdsWithin] with ε hprior capB he
  have he' : 0 < ε := he
  rintro p T U ⟨slope,pos,h₀,sol,sm⟩ z below len i
  have reg := hprior p T U slope pos h₀ sol sm
  obtain ⟨bg,_,sub⟩ := capB p T U slope pos h₀ sol sm
  have hy := sub z below len
  have speed (t) (ht : t ∈ Ico 0 z.1) :
      |PlaneRays.along U i z i t - c (b p) i| ≤ M*(B*ε) := by
    have hw := bg.event_below i hy (Ico_subset_Icc_self ht)
    have hw' : Below T (event U i z t) := ⟨hw.1,(lt_min_iff.mp hw.2).1⟩
    exact (lip i _ (bg.states _ hw) _ (hbk p)).trans
      (mul_le_mul_of_nonneg_left (reg _ hw' (ht.2.le.trans len)).1 hM.le)
  exact (drift bg hy i speed).trans
    ((mul_le_mul_of_nonneg_left len (by positivity)).trans_eq (by field_simp; ring))

theorem offset_bound (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hs : ∀ p x, D < |x| → φ p x = 0) :
    ∃ M > (0:ℝ), ∀ i p, |(timingData (hb p) (hm p) i).ξ| ≤ M := by
  refine ((eventually_gt_atTop (0:ℝ)).and ?_).exists
  apply eventually_all.mpr
  intro i
  have hξ := (timing_continuous hb hc hs hm hf i).2.2.2.1
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hξ.continuousOn
  filter_upwards [eventually_ge_atTop B] with M hM
  intro p
  rw [← Real.norm_eq_abs]
  exact (hB p (mem_univ _)).trans hM

variable {t x u v a₀ c₀ T ξ δ k C M : ℝ}

theorem center_band (hc : |c₀| ≤ 2) (hξ : |ξ| ≤ M)
    (ht : |t-T| ≤ δ) (hx : |x-(a₀+c₀*t)| ≤ C) :
    |x-(c₀*T+ξ)-a₀| ≤ C+2*δ+M := by
  have h₁ : |c₀*(t-T)| ≤ 2*δ := by
    rw [abs_mul]
    exact mul_le_mul hc ht (abs_nonneg _) (by norm_num)
  rw [show x-(c₀*T+ξ)-a₀ = x-(a₀+c₀*t) + c₀*(t-T) - ξ by ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hx h₁)) hξ)

theorem exclude_foreign (hc : |u| ≤ 2) (hξ : |ξ| ≤ M)
    (ht : |t-T| ≤ δ) (hx : |x-(c₀+v*t)| ≤ C) (ha : |c₀| ≤ A)
    (hk : |x-(u*T+ξ)| ≤ k) (hg : 3/4 < |u-v|)
    (late : 2*(k+C+A+2*δ+M) < t) : False := by
  have h₁ : |u*(t-T)| ≤ 2*δ := by
    rw [abs_mul]
    exact mul_le_mul hc ht (abs_nonneg _) (by norm_num)
  have ht₀ : 0 ≤ t := by
    linarith only [late,hk,hx,ha,h₁,hξ,abs_nonneg (x-(u*T+ξ)),abs_nonneg (x-(c₀+v*t)),
      abs_nonneg c₀,abs_nonneg (u*(t-T)),abs_nonneg ξ]
  have h₂ : |(u-v)*t| ≤ k+C+A+2*δ+M := by
    rw [show (u-v)*t = ((x-(c₀+v*t))-(x-(u*T+ξ))) + c₀ + u*(t-T) - ξ by ring]
    rw [add_comm k C]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hx hk)) ha))
        h₁)) hξ)
  rw [abs_mul,abs_of_nonneg ht₀] at h₂
  linarith only [h₂,late,ht₀,mul_le_mul_of_nonneg_right hg.le ht₀]

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.displacement_bound
