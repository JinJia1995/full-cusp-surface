import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! A causal arc has constant sign on a left tail if every zero of its
graph lapse is a strict crossing from negative to positive. -/
set_option autoImplicit false
open Set

namespace MHDFourCusp.TiltedSeam

def Upcrossing (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ δ > 0, (∀ x ∈ Ioo (t-δ) t, f x < 0) ∧
    (∀ x ∈ Ioo t (t+δ), 0 < f x)

variable {f : ℝ → ℝ} {a b : ℝ}

theorem ordered_zeros_impossible (hf : ContinuousOn f (Ioc a b))
    (cross : ∀ t ∈ Ioo a b, f t = 0 → Upcrossing f t)
    {p q : ℝ} (hp : p ∈ Ioo a b) (hq : q ∈ Ioo a b) (hpq : p < q)
    (ep : f p = 0) (eq : f q = 0) : False := by
  obtain ⟨δ,hδ,_,hpos⟩ := cross p hp ep
  let c := (p + min (p+δ) q) / 2
  have pcm : p < min (p+δ) q := lt_min (by linarith) hpq
  have pc : p < c := by dsimp [c]; linarith
  have cmin : c < min (p+δ) q := by dsimp [c]; linarith
  have cq := cmin.trans_le (min_le_right _ _)
  have fc := hpos c ⟨pc,cmin.trans_le (min_le_left _ _)⟩
  have hcq : Icc c q ⊆ Ioc a b := fun _ h =>
    ⟨hp.1.trans_le (pc.le.trans h.1),h.2.trans hq.2.le⟩
  let S := Icc c q ∩ f ⁻¹' ({0} : Set ℝ)
  have hcS : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hf.mono hcq).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    inter_subset_left
  have hqS : q ∈ S := ⟨right_mem_Icc.mpr cq.le,eq⟩
  obtain ⟨k,hk,hmin⟩ := hcS.exists_isMinOn ⟨q,hqS⟩ continuous_id.continuousOn
  have eₖ : f k = 0 := hk.2
  have ck : c < k := lt_of_le_of_ne hk.1.1 (by
    intro ec
    exact fc.ne' (ec ▸ eₖ))
  have hk' : k ∈ Ioo a b := ⟨(hp.1.trans pc).trans ck,hk.1.2.trans_lt hq.2⟩
  obtain ⟨η,hη,hneg,_⟩ := cross k hk' eₖ
  let d := (max c (k-η)+k)/2
  have dm : max c (k-η) < k := max_lt ck (by linarith)
  have md : max c (k-η) < d := by dsimp [d]; linarith
  have dk : d < k := by dsimp [d]; linarith
  have cd := (le_max_left c (k-η)).trans_lt md
  have fd := hneg d ⟨(le_max_right c (k-η)).trans_lt md,dk⟩
  have bd : Icc c d ⊆ Ioc a b := fun _ hx =>
    ⟨(hp.1.trans pc).trans_le hx.1,
      hx.2.trans (dk.le.trans (hk.1.2.trans hq.2.le))⟩
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc' cd.le (hf.mono bd)
    (show (0:ℝ) ∈ Icc (f d) (f c) from ⟨fd.le,fc.le⟩)
  have hyS : y ∈ S := ⟨⟨hy.1,hy.2.trans (dk.le.trans hk.1.2)⟩,ey⟩
  exact (not_le_of_gt (hy.2.trans_lt dk)) (hmin hyS)

/-- No uniform neighborhood around the first zero is needed. We only need
a tail on which the solution representative is always the same. -/
theorem left_tail_sign (hab : a < b) (hf : ContinuousOn f (Ioc a b))
    (cross : ∀ t ∈ Ioo a b, f t = 0 → Upcrossing f t) :
    ∃ c ∈ Ioo a b, (∀ t ∈ Ioc a c, f t < 0) ∨ (∀ t ∈ Ioc a c, 0 < f t) := by
  classical
  have nz : ∃ c ∈ Ioo a b, ∀ t ∈ Ioc a c, f t ≠ 0 := by
    by_cases h : ∃ q ∈ Ioo a b, f q = 0
    · obtain ⟨q,hq,eq⟩ := h
      refine ⟨(a+q)/2,⟨by linarith [hq.1],by linarith [hq.1,hq.2]⟩,?_⟩
      intro t ht et
      have tq : t < q := ht.2.trans_lt (by linarith [hq.1])
      exact ordered_zeros_impossible hf cross ⟨ht.1,tq.trans hq.2⟩ hq tq et eq
    · have hc : (a+b)/2 ∈ Ioo a b := ⟨by linarith,by linarith⟩
      exact ⟨(a+b)/2,hc,fun t ht et => h ⟨t,⟨ht.1,ht.2.trans_lt hc.2⟩,et⟩⟩
  obtain ⟨c,hc,hn⟩ := nz
  refine ⟨c,hc,?_⟩
  rcases lt_or_gt_of_ne (hn c ⟨hc.1,le_rfl⟩) with hneg | hpos
  · left
    intro t ht
    by_contra! H
    obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' ht.2
      (hf.mono (fun _ hx => ⟨ht.1.trans_le hx.1,hx.2.trans hc.2.le⟩))
      (show (0:ℝ) ∈ Icc (f c) (f t) from ⟨hneg.le,H⟩)
    exact hn z ⟨ht.1.trans_le hz.1,hz.2⟩ hz0
  · right
    intro t ht
    by_contra! H
    obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc ht.2
      (hf.mono (fun _ hx => ⟨ht.1.trans_le hx.1,hx.2.trans hc.2.le⟩))
      (show (0:ℝ) ∈ Icc (f t) (f c) from ⟨H,hpos.le⟩)
    exact hn z ⟨ht.1.trans_le hz.1,hz.2⟩ hz0

end MHDFourCusp.TiltedSeam

#print axioms MHDFourCusp.TiltedSeam.left_tail_sign
