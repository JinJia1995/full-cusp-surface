import MHDFourCusp.GeneralRoof

/-!
# Joint lower bounds under the corrected graph

The graph itself and all constants are constructed from the data before
choosing a particular development. The two pointwise remainder statements
are used only at points already reached.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Localization

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {S : Set ℝ} {η K M δ r L : ℝ}

private theorem exclude_point {d : Profile} (h : d.Control S η K)
    (hspeed : |d.c| ≤ 7/4) (hM : 0 ≤ M) (hδ : 0 < δ) {ε : ℝ}
    (hε : 0 < ε) (h₁ : ε ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hC' : ∀ a ∈ S, |a| + |d.ξ| + L*K + M ≤ C)
    (hw : (8*C+2*δ)*ε ≤ r)
    (he : d.lowerCost η K M (d.window K M L) * ε ≤ d.k*δ/2) :
    d.Exclusion S M δ r L ε := by
  intro T X₀ b R i hR ht₀ hx₀ t a J X ha ht hx hJ hX
  have hl := (le_div_iff₀' hε).mp (hx.trans (hR.bounds X).2)
  have htime : t ≤ T i := by
    apply hR.before i hδ.le hC ((le_div_iff₀ hε).mpr hw) hx
    rw [hx₀,ht₀,sub_add_cancel]
    exact (h.coarse_position ha hM hε h₁ ht hl hX).trans
      (add_le_add (mul_le_mul_of_nonneg_right hspeed (abs_nonneg _)) (hC' a ha))
  rw [ht₀] at htime
  refine ⟨htime,?_⟩
  rw [mul_comm (min 1 (d.k*δ/2)) ε]
  refine PlaneRoof.spacing_lower d.k_pos hε (half_pos h.positive).le htime
    (σ := d.σ) (H := d.window K M L) (a := a) (a₀ := d.a₀) ?_ ?_ he (h.coarse ha hM hε h₁ ht hl hJ) ?_
  · rw [Profile.time,add_sub_cancel_right,mul_comm ε,mul_assoc,mul_div_cancel₀ _ hε.ne',
      mul_comm,d.normalized]
  · have hu : d.σ + (Profile.coarseCost K M L + 1) / d.k ≤ d.window K M L := le_max_right _ _
    have hv := (div_le_iff₀ d.k_pos).mp (le_sub_iff_add_le'.mpr hu)
    linarith only [hv]
  · intro hu
    have hΔ : |t-d.time ε| ≤ d.window K M L :=
      abs_le.mpr ⟨hu,by linarith only [htime,hδ,d.window_pos K M L]⟩
    simpa only [sq_abs] using h.lower ha hε rfl hΔ hJ

private theorem uniform_exclusion (d : A → Profile) (hS : IsCompact S)
    (h : ∀ p, (d p).Control S η K) (hspeed : ∀ p, |(d p).c| ≤ 7/4)
    (ht : Continuous fun p => (d p).τ) (hσ : Continuous fun p => (d p).σ)
    (hξ : Continuous fun p => (d p).ξ) (hk : Continuous fun p => (d p).k)
    (hM : 0 ≤ M) (hδ : 0 < δ) (hr : 0 < r) (L : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p, (d p).Exclusion S M δ r L ε := by
  obtain ⟨a,ha⟩ := hS.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨x,hx⟩ := isCompact_univ.exists_bound_of_continuousOn hξ.continuousOn
  let C := |a+x+L*K+M|
  have hC (p) (z) (hz : z ∈ S) : |z| + |(d p).ξ| + L*K + M ≤ C := by
    have h₁ : |z| ≤ a := by simpa only [id_eq,Real.norm_eq_abs] using ha z hz
    have h₂ : |(d p).ξ| ≤ x := by simpa only [Real.norm_eq_abs] using hx p (mem_univ _)
    exact le_trans (by linarith only [h₁,h₂]) (le_abs_self (a+x+L*K+M))
  have hw : ∀ᶠ ε in 𝓝 (0:ℝ), (8*C+2*δ)*ε < r :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa using hr)
  have hwin : Continuous fun p => (d p).window K M L :=
    continuous_const.max (hσ.add (continuous_const.div hk (fun p => (d p).k_pos.ne')))
  have ha' := (hσ.abs.add hwin).mul (continuous_const (y := K))
  have hc : Continuous fun p => (d p).lowerCost η K M ((d p).window K M L) :=
    (continuous_const.add ha').add
      ((((ha'.add continuous_const).add (ht.mul continuous_const)).pow 2).div_const (2*η))
  have hsmall := uniform_lt
    ((hc.comp (show Continuous (Prod.snd : ℝ × A → A) from continuous_snd)).mul continuous_fst)
    (((hk.mul (continuous_const (y := δ))).div_const 2).comp continuous_snd)
    (fun p => by simpa using half_pos (mul_pos (d p).k_pos hδ))
  filter_upwards [hsmall,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    hw.filter_mono nhdsWithin_le_nhds] with ε he hs hw
  exact fun p => exclude_point (h p) (hspeed p) hM hδ hs.1 hs.2.le
    (abs_nonneg _) (hC p) hw.le (he p).le

variable {b : A → ℝ} {φ : A → ℝ → State} {a τ : A → Family → ℝ} {D : ℝ}

theorem four_plateaus (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hS : IsCompact S) (hv : Convex ℝ S) (hi : Icc (-D) D ⊆ S) :
    let d := fun p i => timingData (hb p) (hm p) i
    ∃ η > (0:ℝ), ∀ M δ : ℝ, 0 ≤ M → 0 < δ →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p, ∃ R, PlaneRoof.Graph
        (fun i => (d p i).time ε - δ) (fun i => (d p i).position ε)
        (η/2/ε) ((2/η)/ε) (η/4/2/ε) R ∧ Cauchy.Admissible (fun x _ => R x) ∧
      ∀ i t x J X, x ∈ S → 0 ≤ t → t ≤ R X →
        (d p i).Spacing M ε t x J → (d p i).Position M ε t x X →
        t ≤ (d p i).time ε - δ ∧ min 1 (η*δ/2) * ε ≤ J := by
  intro d
  obtain ⟨η,K,hη,_,hu,hg⟩ := corrected_graph hb hc hs hm hf hS hv hi
  refine ⟨η,hη,?_⟩
  intro M δ hM hδ
  have h₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i p,
      (d p i).Exclusion S M δ (η/4/2) (2/η) ε := by
    apply eventually_all.mpr
    intro i
    obtain ⟨ht,_,hσ,hξ,hk⟩ := timing_continuous hb hc hs hm hf i
    exact uniform_exclusion (fun p => d p i) hS (fun p => (hu i p).1)
      (fun p => (abs_c i (hb p)).le) ht hσ hξ hk hM hδ (by positivity) _
  filter_upwards [h₀,hg δ,self_mem_nhdsWithin] with ε h hR he
  intro p
  obtain ⟨R,hR,ha⟩ := hR p
  refine ⟨R,hR,ha,?_⟩
  intro i t x J X hx ht hX hJ hpos
  obtain ⟨h₁,h₂⟩ := h i p _ _ _ _ i hR rfl rfl t x J X hx ht hX hJ hpos
  refine ⟨h₁,le_trans ?_ h₂⟩
  exact mul_le_mul_of_nonneg_right (min_le_min le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hu i p).2 hδ.le)
      (by norm_num))) (le_of_lt he)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.four_plateaus
