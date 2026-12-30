import FullCuspBoundary
import MHDFourCusp.TiltedSeamCrossing

/-! Completeness of the clipped development. Only the trace over the
raised region is used. Its far graph may be artificial. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.TiltedSeam
open Cusp Cusp.FullBoundary Cartesian Set Filter MeasureTheory
open scoped Topology

variable {n : ℕ} {E : Type}
variable {B : E → Set (Space n)} {u v : Space n → E}
variable {O : Set (Space n)} {R T : Space n → ℝ}

def clipped (O : Set (Space n)) (R T : Space n → ℝ) : Set (Space n) :=
  {p | (p ∈ O ∧ time n p < R p) ∨ (R p ≤ time n p ∧ time n p < T p)}

def pasted (R : Space n → ℝ) (u v : Space n → E) (p : Space n) : E :=
  if time n p < R p then u p else v p

private theorem right_subarc {γ : ℝ → Space n} {a b c : ℝ}
    (h : Arc B u γ a b) (hc : c ≤ b) : Arc B u γ a c := by
  have H : Ioc a c ⊆ Ioc a b := Ioc_subset_Ioc_right hc
  refine ⟨h.cont.mono H,fun t ht => h.time_eq t (H ht),
    fun r s hr hrs hs => h.ac r s hr hrs (hs.trans hc),?_⟩
  filter_upwards [h.speed] with t ht ht'
  exact ht ⟨ht'.1,ht'.2.trans_le hc⟩

private theorem arc_distance_local {γ : ℝ → Space n} {a b r s M : ℝ}
    (h : Arc B u γ a b) (hr : a < r) (hrs : r ≤ s) (hs : s ≤ b)
    (bound : ∀ t ∈ Ioc r s, ∀ w ∈ B (u (γ t)), ‖w‖ ≤ M) :
    dist (γ s) (γ r) ≤ M*(s-r) := by
  have avoid : ∀ᵐ t : ℝ, t ≠ b := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_ne_iff] using (measure_singleton (μ := MeasureTheory.volume) b)
  have hderiv : ∀ᵐ t : ℝ, t ∈ uIoc r s → ‖deriv γ t‖ ≤ M := by
    rw [uIoc_of_le hrs]
    filter_upwards [avoid,h.speed] with t ht hv hi
    have ht' : t ∈ Ioo a b :=
      ⟨hr.trans hi.1,lt_of_le_of_ne (hi.2.trans hs) ht⟩
    exact bound t hi _ (hv ht')
  rw [dist_eq_norm,(h.ac r s hr hrs hs).2]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hrs)] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hderiv

variable {M L : ℝ}

/-- The old graph may be flat outside the trusted patch. At a nonflat
section only a local speed bound of the old solution is needed. -/
def OldEdge (B : E → Set (Space n)) (u : Space n → E)
    (O : Set (Space n)) (R : Space n → ℝ) (M : ℝ) : Prop :=
  ∀ p ∈ O, time n p = R p →
    (R =ᶠ[𝓝 p] fun _ => R p) ∨
    (∀ᶠ q in 𝓝 p, ∀ w ∈ B (u q), ‖w‖ ≤ M)

theorem clipped_complete (hO : CompletePast B u O)
    (cR : Continuous R) (hM : 0 < M) (hL : 0 ≤ L) (small : L*M < 1)
    (sR : ∀ p q, R p-R q ≤ L*dist p q)
    (sT : ∀ p q, T p-T q ≤ L*dist p q)
    (edge : OldEdge B u O R M)
    (seam : ∀ p, time n p = R p → time n p < T p → p ∈ O)
    (speed : ∀ p, R p ≤ time n p → time n p < T p → ∀ w ∈ B (v p), ‖w‖ ≤ M) :
    CompletePast B (pasted R u v) (clipped O R T) := by
  intro γ a b ha hab arc cover
  let g := fun s => s-R (γ s)
  have hgs : ContinuousOn g (Ioc a b) :=
    continuousOn_id.sub (cR.comp_continuousOn arc.cont)
  have cross (t : ℝ) (ht : t ∈ Ioo a b) (zt : g t = 0) : Upcrossing g t := by
    have timeq := arc.time_eq t ⟨ht.1,ht.2.le⟩
    have zr : time n (γ t) = R (γ t) := timeq.trans (sub_eq_zero.mp zt)
    have above : time n (γ t) < T (γ t) := by
      rcases cover (show t ∈ Ioc a b from ⟨ht.1,ht.2.le⟩) with h | h
      · exact False.elim ((ne_of_lt h.2) zr)
      · exact h.2
    have ho := seam (γ t) zr above
    have cont : ContinuousAt γ t := (arc.cont t ⟨ht.1,ht.2.le⟩).continuousAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ioc_self)
    rcases edge (γ t) ho zr with hflat | hfast
    · have H := cont.tendsto.eventually hflat
      obtain ⟨δ,hδ,hflat⟩ := Metric.eventually_nhds_iff.mp H
      refine ⟨δ,hδ,?_,?_⟩
      · intro x hx
        have hxδ : dist x t < δ := by
          rw [Real.dist_eq,abs_lt]
          constructor <;> linarith [hx.1,hx.2]
        change x - R (γ x) < 0
        rw [hflat hxδ,← zr,timeq]
        exact sub_neg.mpr hx.2
      · intro x hx
        have hxδ : dist x t < δ := by
          rw [Real.dist_eq,abs_lt]
          constructor <;> linarith [hx.1,hx.2]
        change 0 < x - R (γ x)
        rw [hflat hxδ,← zr,timeq]
        exact sub_pos.mpr hx.1
    · obtain ⟨δ,hδ,hspeed⟩ := Metric.eventually_nhds_iff.mp (cont.tendsto.eventually hfast)
      let κ := min δ (min (t-a) (b-t))
      have hκ : 0 < κ := lt_min hδ (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
      have κδ : κ ≤ δ := min_le_left _ _
      have κa : κ ≤ t-a := (min_le_right _ _).trans (min_le_left _ _)
      have κb : κ ≤ b-t := (min_le_right _ _).trans (min_le_right _ _)
      have sp (y : ℝ) (hy : y ∈ Ioo (t-κ) (t+κ)) :
          ∀ w ∈ B (pasted R u v (γ y)), ‖w‖ ≤ M := by
        have inside : y ∈ Ioc a b := ⟨by linarith [hy.1],by linarith [hy.2]⟩
        by_cases h : time n (γ y) < R (γ y)
        · have dy : dist y t < δ := by
            rw [Real.dist_eq,abs_lt]
            constructor <;> linarith [hy.1,hy.2]
          simpa only [pasted,if_pos h] using hspeed dy
        · rcases cover inside with h' | h'
          · exact False.elim (h h'.2)
          · simpa only [pasted,if_neg h] using speed (γ y) h'.1 h'.2
      have inc {r s : ℝ} (hr : t-κ < r) (hrs : r < s) (hs : s < t+κ) :
          g r < g s := by
        have hd := arc_distance_local arc (show a < r by linarith) hrs.le
          (show s ≤ b by linarith)
          (fun y hy => sp y ⟨hr.trans hy.1,hy.2.trans_lt hs⟩)
        have hh := (sR (γ s) (γ r)).trans (mul_le_mul_of_nonneg_left hd hL)
        have hsmall := mul_lt_mul_of_pos_right small (sub_pos.mpr hrs)
        change r - R (γ r) < s - R (γ s)
        linarith only [hh,hsmall]
      refine ⟨κ,hκ,?_,?_⟩
      · intro x hx
        simpa only [zt] using (inc hx.1 hx.2 (by linarith) : g x < g t)
      · intro x hx
        simpa only [zt] using (inc (by linarith) hx.1 hx.2 : g t < g x)
  obtain ⟨c,hc,hcases⟩ := left_tail_sign hab hgs cross
  have arcC := right_subarc arc hc.2.le
  have ic : Ioc a c ⊆ Ioc a b := Ioc_subset_Ioc_right hc.2.le
  have na := Ioc_mem_nhdsGT hc.1
  rcases hcases with neg | pos
  · have hcO (t : ℝ) (ht : t ∈ Ioc a c) : γ t ∈ O ∧ time n (γ t) < R (γ t) := by
      have H : time n (γ t) < R (γ t) := (arc.time_eq _ (ic ht)).trans_lt (sub_neg.mp (neg t ht))
      exact (cover (ic ht)).resolve_right (fun h => not_lt_of_ge h.1 H)
    have arcO := arcC.transfer (v := u) le_rfl
      (fun t ht => if_pos (hcO t ht).2)
    obtain ⟨p,hp,lim⟩ := hO ha hc.1 arcO fun t ht => (hcO t ht).1
    have idlim : Tendsto (fun t : ℝ => t) (𝓝[>] a) (𝓝 a) := nhdsWithin_le_nhds
    have tp : time n p = a := tendsto_nhds_unique_of_eventuallyEq
      (((time n).continuous.tendsto p).comp lim) idlim
      (eventually_of_mem na fun t ht => arcC.time_eq t ht)
    have le : time n p ≤ R p :=
      le_of_tendsto_of_tendsto (((time n).continuous.tendsto p).comp lim)
        ((cR.tendsto p).comp lim) (eventually_of_mem na fun t ht => (hcO t ht).2.le)
    refine ⟨p,Or.inl ⟨hp,?_⟩,lim⟩
    by_contra! ge
    have eq := le_antisymm le ge
    rcases edge p hp eq with flat | fast
    · have H := (lim.eventually flat).and (eventually_of_mem na fun t ht => ht)
      obtain ⟨t,e,ht⟩ := H.exists
      have h := (hcO t ht).2
      rw [e,← eq,tp,arcC.time_eq t ht] at h
      exact (not_lt_of_ge ht.1.le) h
    · have H := (lim.eventually fast).and (eventually_of_mem na fun t ht => ht)
      obtain ⟨d,hd,hball⟩ := (nhdsGT_basis a).eventually_iff.mp H
      let e := (a+min c d)/2
      have amin : a < min c d := lt_min hc.1 hd
      have ae : a < e := by dsimp [e]; linarith
      have emin : e < min c d := by dsimp [e]; linarith
      have ec : e ≤ c := emin.le.trans (min_le_left _ _)
      have eD : Ioc a e ⊆ Ioo a d :=
        fun _ h => ⟨h.1,h.2.trans_lt (emin.trans_le (min_le_right _ _))⟩
      obtain ⟨p',lim',te,dist⟩ := bounded_arc_limit (right_subarc arcO ec) ae hM
        (fun t ht => (hball (eD ht)).1)
      have E : p' = p := tendsto_nhds_unique lim' lim
      subst p'
      have h := (sR (γ e) p).trans (mul_le_mul_of_nonneg_left dist hL)
      have hgap := mul_lt_mul_of_pos_right small (sub_pos.mpr ae)
      have he := (hcO e ⟨ae,ec⟩).2
      rw [arcC.time_eq e ⟨ae,ec⟩] at he
      linarith only [he,h,hgap,eq,tp]
  · have hNew (t : ℝ) (ht : t ∈ Ioc a c) :
        R (γ t) ≤ time n (γ t) ∧ time n (γ t) < T (γ t) := by
      have H : R (γ t) < time n (γ t) :=
        (sub_pos.mp (pos t ht)).trans_eq (arcC.time_eq t ht).symm
      exact (cover (ic ht)).resolve_left (fun h => (not_lt_of_ge H.le) h.2)
    have arcV := arcC.transfer (v := v) le_rfl
      (fun t ht => if_neg (not_lt_of_ge (hNew t ht).1))
    obtain ⟨p,lim,tp,dist⟩ := bounded_arc_limit arcV hc.1 hM
      (fun t ht => speed _ (hNew t ht).1 (hNew t ht).2)
    refine ⟨p,Or.inr ⟨?_,?_⟩,lim⟩
    · exact le_of_tendsto_of_tendsto ((cR.tendsto p).comp lim)
        (((time n).continuous.tendsto p).comp lim)
        (eventually_of_mem na fun t ht => (hNew t ht).1)
    · have h := (sT (γ c) p).trans (mul_le_mul_of_nonneg_left dist hL)
      have hh := (hNew c ⟨hc.1,le_rfl⟩).2
      rw [arcC.time_eq c ⟨hc.1,le_rfl⟩] at hh
      have hgap := mul_lt_mul_of_pos_right small (sub_pos.mpr hc.1)
      linarith only [tp,h,hh,hgap]

end MHDFourCusp.TiltedSeam

#print axioms MHDFourCusp.TiltedSeam.clipped_complete
