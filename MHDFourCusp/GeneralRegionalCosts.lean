import MHDFourCusp.GeneralSpectrum
import MHDFourCusp.BootstrapRegion

/-!
# Uniform constants for the weak equations on a general magnetic tube

The high order route estimate only uses the common gap at the
point of a crossing and the speed bound. The weak induction and
all the commuted derivative estimates therefore apply on one compact
state set enclosing the admissible backgrounds.
-/

set_option autoImplicit false
set_option maxHeartbeats 470000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Set Topology Wall WeakEstimate

variable {K : Set State} {N : ℕ} {I B L A δ : ℝ}

theorem zone_speed (i : Family) {u : State} (hu : u ∈ zone) :
    |eigenvalue i u| < 2 := by
  have hs : |relSpeed i u| < 7/4 := by
    rw [relSpeed,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
      show |i.sign| = 1 by rcases i.sign_cases with h|h <;> norm_num [h],one_mul]
    rcases i.branch_cases with h|h
    · exact ((root_band i hu).1 h).2
    · exact lt_trans ((root_band i hu).2 h).2 (by norm_num)
  rw [eigenvalue]
  exact (abs_add_le _ _).trans_lt (by linarith only [hs,hu.2.2.2.2])

theorem zone_gap (hz : K ⊆ zone) : PlaneRays.Gap K (1/2) :=
  fun i j hij _ hu _ hv => le_trans (by norm_num : (1:ℝ)/2 ≤ 5/8)
    (crossing_gap (Family.lt_iff.mp hij) (hz hu) (hz hv)).le

theorem zone_uniform (hk : IsCompact K) (hz : K ⊆ zone) (N : ℕ) :
    ∃ C W, Uniform N K C W := by
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  have hM : ∀ i, ∀ u ∈ K, |mhd.c i u| ≤ 2 :=
    fun i _ hu => (zone_speed i (hz hu)).le
  have hg : ∀ i j, i ≠ j → ∀ u ∈ K, 1/2 ≤ |mhd.c i u - mhd.c j u| :=
    fun i j h _ hu => le_trans (by norm_num : (1:ℝ)/2 ≤ 3/4)
      (characteristic_gap h (hz hu)).le
  obtain ⟨C,hC,hc⟩ := exterior_constant hk ho N
  have h := finite_wall_bound mhd N 8 hk ho hM (by norm_num : (0:ℝ) < 1/2) hg
  norm_num [multiplier,max_def] at h
  obtain ⟨W,hW,hw⟩ := h
  exact ⟨C,W,hC,hW,hc,hw⟩

/-- Constants for the same raw strip used in the pure time and weak
estimates. At a wall the induction only asks for estimates of strictly
smaller orders at the terminal event. -/
theorem weak_step (hk : IsCompact K) (hz : K ⊆ zone)
    (hi : 0 ≤ I) (hb : lead N I < B) (hl : 0 ≤ L) (ha : 0 < A) (hd : 0 < δ) :
    ∃ H : ℝ, B ≤ H ∧ (∀ d : PureTime.Input K N B, PureTime.Pure d H) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (n : ℕ) (b : ℝ) (U : Profile) (R : Set Track),
      2 ≤ n → Covered R → (∀ P ∈ R, RawPrior P U b K N n I B L A δ ε) →
      ∀ m ≤ N, ∀ P ∈ R, ∀ k, P.b ∈ P.region k → |P.value mhd U m k P.b| < B * ε^n := by
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  have hB : 0 ≤ B := le_trans (by unfold lead; positivity) hb.le
  obtain ⟨C,W,hc⟩ := zone_uniform hk hz N
  obtain ⟨H,hH,hu⟩ := PureTime.uniform hk ho hB N
  obtain ⟨e,he,hsmall⟩ := threshold hB hb (error N C W B H L A δ)
  refine ⟨H,hH,hu,?_⟩
  filter_upwards [Ioo_mem_nhdsGT he] with ε hε
  intro n b U R hn cover prior m hm P hp k hregion
  obtain ⟨hs,hp',he'⟩ := hsmall ε hε.1 hε.2
  have hw := WeakEstimate.close cover
    (fun Q hQ => (prior Q hQ).toPrior hB hH hu hε.1.le hs (by omega))
    ⟨hn,hi,hB,hB.trans hH,hl,ha,hd,hε.1,hs,hp' n (by omega)⟩ hc he'
  exact (hw m hm P hp k hregion).2

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.weak_step
