import MHDFourCusp.GeneralTiming

/-!
# Quantitative bounds for the predictions on a compact family

The constants are chosen jointly over the four families, the field
and the smooth perturbation. No order of the four predicted times
enters the bounds.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Localization
open scoped ContDiff

variable {A : Type*} [TopologicalSpace A] {b : A → ℝ} {φ : A → ℝ → State}
    {a τ : A → Family → ℝ} {D : ℝ} {S : Set ℝ}

theorem timing_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n)) (i : Family) :
    let d := fun p => timingData (hb p) (hm p) i
    LabelJets (fun p => (d p).P) ∧ LabelJets (fun p => (d p).B) ∧
    LabelJets (fun p => (d p).Q) ∧ LabelJets (fun p => (d p).V) := by
  intro d
  have hj := profile_jets (fun p => (hm p).profile) hf
  have hg := LabelJets.const (genuine_continuous hb hc i)
  have hp := projection_jets hb hc hj i
  exact ⟨hg.mul hp.slope,B_jets hb hc hj i,
    Q_jets hb hc (fun p => (hm p).profile) hf hs i,hg.mul hp⟩

theorem timing_continuous (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n)) (i : Family) :
    let d := fun p => timingData (hb p) (hm p) i
    Continuous (fun p => (d p).τ) ∧ Continuous (fun p => (d p).c) ∧
    Continuous (fun p => (d p).σ) ∧ Continuous (fun p => (d p).ξ) ∧
    Continuous (fun p => (d p).k) := by
  intro d
  obtain ⟨hp,hB,hQ,hV⟩ := timing_jets hb hc hs hm hf i
  have ha := label_continuous hb hc hs hm hf i
  have ht := arrival_continuous hb hc hs hm hf i
  have hpair := continuous_id.prodMk ha
  exact ⟨ht,speed_continuous hb hc i,
    (ht.mul (hB.joint.comp hpair)).add ((ht.pow 2).mul (hQ.joint.comp hpair)),
    ha.add (ht.mul (hV.joint.comp hpair)),(hp.joint.comp hpair).neg⟩

variable [CompactSpace A]

theorem LabelJets.uniform {f : A → ℝ → ℝ} (h : LabelJets f)
    (hs : IsCompact S) (hv : Convex ℝ S) :
    ∀ᶠ K : ℝ in atTop, ∀ p, Localization.Uniform (f p) S K := by
  obtain ⟨c,hc⟩ := (isCompact_univ.prod hs).exists_bound_of_continuousOn
    h.joint.continuousOn
  obtain ⟨d,hd⟩ := (isCompact_univ.prod hs).exists_bound_of_continuousOn
    h.slope.joint.continuousOn
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop d] with K hk hk'
  intro p
  constructor
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hc (p,x) ⟨mem_univ _,hx⟩).trans hk
  · intro x hx y hy
    simp only [← Real.norm_eq_abs]
    exact hv.norm_image_sub_le_of_norm_deriv_le
      (fun w _ => (h.1 p).differentiable (by simp) w)
      (fun w hw => (hd (p,w) ⟨mem_univ _,hw⟩).trans hk') hy hx

theorem uniform_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hS : IsCompact S) (hv : Convex ℝ S) (n : ℕ) :
    ∀ᶠ K : ℝ in atTop, ∀ i p,
      let d := timingData (hb p) (hm p) i
      Localization.Uniform (iteratedDeriv n d.P) S K ∧
      Localization.Uniform (iteratedDeriv n d.B) S K ∧
      Localization.Uniform (iteratedDeriv n d.Q) S K ∧
      Localization.Uniform (iteratedDeriv n d.V) S K := by
  apply eventually_all.mpr
  intro i
  obtain ⟨hp,hB,hQ,hV⟩ := timing_jets hb hc hs hm hf i
  filter_upwards [(hp.jets n).uniform hS hv,(hB.jets n).uniform hS hv,
    (hQ.jets n).uniform hS hv,(hV.jets n).uniform hS hv] with K hp hB hQ hV
  exact fun p => ⟨hp p,hB p,hQ p,hV p⟩

theorem control (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hS : IsCompact S) (hv : Convex ℝ S) (hi : Icc (-D) D ⊆ S) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ i p,
      let d := timingData (hb p) (hm p) i
      d.Control S η K ∧ η ≤ d.k ∧ η ≤ d.τ ∧ d.τ ≤ 1/η ∧
      ∀ j, i ≠ j → 2*|τ p i-τ p j| + η ≤ |c (b p) i*τ p i-c (b p) j*τ p j| := by
  have hK := uniform_jets hb hc hs hm hf hS hv 0
  simp only [iteratedDeriv_zero] at hK
  obtain ⟨K,hk,hK⟩ := ((eventually_gt_atTop (0:ℝ)).and hK).exists
  obtain ⟨η,hη,h⟩ := ((show ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η from self_mem_nhdsWithin).and
    (uniform_test hb hc hs hm hf hS)).exists
  refine ⟨η,K,hη,hk,?_⟩
  intro i p d
  obtain ⟨hk',ht,ht',_,hq,hg⟩ := h i p
  obtain ⟨hp,hB,hQ,hV⟩ := hK i p
  rw [← timingData_k (hb p) (hm p) i] at hk'
  exact ⟨⟨hi (abs_le.mp (label_bound hs hm p i)),hη,hk,hq,hp,hB,hQ,hV⟩,
    hk',ht,ht',hg⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.control
