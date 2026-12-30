import MHDFourCusp.PlaneFormation

/-!
# Positive spacing below a graph that avoids the four endpoints

On the closed central rectangle use the maximum of the spacing and the
height above the new graph. It is positive even at the unique zero of
the spacing. On the old, open side below the new graph the maximum
is just the original spacing. Outside the rectangle the lower bound
from the first-contact argument already suffices.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD MHD.Linearized FirstContact
open PlaneRays (X)

private theorem separated_truncation {w : Window} {t : ℝ} {R : Set (ℝ × ℝ)}
    {J Y : Scalar} {H : ℝ → ℝ} (h : Truncation w t R J)
    (hy : ContinuousOn (Function.uncurry Y) (w.box t)) (hh : Continuous H)
    (hzero : ∀ b ∈ w.band, J t b = 0 → H (Y t b) < t) :
    ∃ m > (0:ℝ), ∀ q ∈ R, q.1 ≤ H (Y q.1 q.2) → m ≤ J q.1 q.2 := by
  let f := fun q : ℝ × ℝ => max (J q.1 q.2) (q.1 - H (Y q.1 q.2))
  have hf : ContinuousOn f (w.box t) :=
    h.closed.sup (continuous_fst.continuousOn.sub (hh.comp_continuousOn hy))
  have hpos (q : ℝ × ℝ) (hq : q ∈ w.box t) : 0 < f q := by
    apply lt_max_iff.mpr
    rcases hq.1.2.eq_or_lt with he|ht
    · rw [he]
      rcases (h.terminal_nonneg hq.2).eq_or_lt with hz|hp
      · exact Or.inr (sub_pos.mpr (hzero q.2 hq.2 hz.symm))
      · exact Or.inl hp
    · exact Or.inl (h.positive q (h.common ⟨⟨hq.1.1,ht⟩,hq.2⟩))
  have hc : IsCompact (w.box t) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨m,hm,hb⟩ := hc.exists_forall_le' hf hpos
  refine ⟨min m (w.η*w.r^2 - 2*w.C*w.ε^2),lt_min hm (sub_pos.mpr w.narrow),?_⟩
  intro q hq ht
  by_cases ha : q.2 ∈ w.band
  · have hq' : q ∈ w.box t := ⟨Ico_subset_Icc_self (h.times q hq),ha⟩
    have he : f q = J q.1 q.2 :=
      max_eq_left ((sub_nonpos.mpr ht).trans (h.positive q hq).le)
    exact (min_le_left _ _).trans ((hb q hq').trans_eq he)
  · exact (min_le_right _ _).trans (h.exterior hq ha)

private theorem trace_at_label {w : Window} {t a : ℝ} {Y : Scalar}
    (ht : w.left < t) (ha : a ∈ w.band)
    (hy : ContinuousOn (Function.uncurry Y) (w.box t)) :
    Tendsto (fun s => Y s a) (𝓝[<] t) (𝓝 (Y t a)) := by
  have hv : Tendsto (fun s : ℝ => (s,a)) (𝓝[<] t) (𝓝[w.box t] (t,a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (show Tendsto id (𝓝[<] t) (𝓝 t) from nhdsWithin_le_nhds).prodMk_nhds
        tendsto_const_nhds
    · filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      exact ⟨Ioo_subset_Icc_self hs,ha⟩
  exact (hy (t,a) ⟨right_mem_Icc.mpr ht.le,ha⟩).tendsto.comp hv

/-- The traces chosen by `Formation` and `Hit` may be different total
functions. At the label selected by the physical hit, the first trace
has zero spacing and the same position by uniqueness of one-sided
limits. Thus every terminal zero projects to that position. -/
private theorem separated_family {D η r : ℝ} (hD : 0 ≤ D) (hη : 0 < η)
    (hr : 0 < r) (i : Family) (hi : (timingData i).a₀ ∈ Icc (-18:ℝ) 18) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (t a x c : ℝ) (U : PlaneRays.Profile),
      PlaneEndpoint.Formation i 1 D η r ε t c (Icc (-18) 18)
        (Ico ((timingData i).time ε-η) t ×ˢ Icc (-18) 18) U (X U i) →
      PlaneEndpoint.Hit i 1 η r ε t c U (X U i) a x →
      ∀ H : ℝ → ℝ, Continuous H → H x < t →
      ∃ m > (0:ℝ), ∀ s b, s ∈ Ico ((timingData i).time ε-η) t → |b| ≤ 18 →
        s ≤ H (X U i (s,b)) → m ≤ Interaction.spacing (X U i) (s,b) := by
  obtain ⟨_,_,ctrl⟩ := (timingData i).control isCompact_Icc (convex_Icc _ _) hi
  filter_upwards [ctrl.windows hD hη hr] with ε hw t a x c U hform hit H hh htop
  obtain ⟨w,h₀,ha₀,hδ,hr',_,_,_,_,htr⟩ := hw
  obtain ⟨J,Y,v,G,A,a',z,u,hp,_,reg,cusp,_⟩ := hform
  obtain ⟨_,_,_,_,_,_,_,_,_,hc,_,_,hin⟩ := hit.trace
  have h := htr _ _ _ _ reg.base
  have band : w.band = Icc ((timingData i).a₀-r) ((timingData i).a₀+r) := by
    rw [Window.band,ha₀,hr']
  have ha : a ∈ w.band := by rw [band]; exact Ioo_subset_Icc_self hc.interior
  have hy : ContinuousOn (Function.uncurry Y) (w.box t) := by
    rw [Window.box,Window.left,h₀,hδ,band]
    exact reg.base.closedX
  have hz : J t a = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (h.terminal_limit ha) hin.vanishes ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hp.spacing s hs]
    rfl
  have hx : Y t a = x := by
    refine tendsto_nhds_unique_of_eventuallyEq (trace_at_label h.start ha hy)
      hit.singular.1.snd_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hp.position s hs]
    rfl
  have avoid (b) (hb : b ∈ w.band) (hzero : J t b = 0) : H (Y t b) < t := by
    have eq : b = a := (cusp.unique b (band ▸ hb) hzero).trans
      (cusp.unique a (Ioo_subset_Icc_self hc.interior) hz).symm
    rwa [eq,hx]
  obtain ⟨m,hm,hb⟩ := separated_truncation h hy hh avoid
  refine ⟨m,hm,?_⟩
  intro s b hs hlabel hl
  have hq := hb (s,b) ⟨hs,abs_le.mp hlabel⟩
  simp only [hp.spacing s hs.2,hp.position s hs.2] at hq
  exact hq hl

/-- The lower bound is uniform over the four families. It may depend
on the height H and on ε. No slope condition on H is needed. -/
theorem terminal_separation {D r η : ℝ} (hD : 0 ≤ D) (hη : 0 < η)
    (hr : 0 < r) (hr' : r ≤ 1) (C : Family → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U t a x, PlaneFormation ε η D r C T U t a x →
      ∀ H : ℝ → ℝ, Continuous H → (∀ i, H (x i) < t i) →
      ∃ m > (0:ℝ), ∀ i s b, s ∈ Ico ((timingData i).time ε-η) (t i) → |b| ≤ 18 →
        s ≤ H (X U i (s,b)) → m ≤ Interaction.spacing (X U i) (s,b) := by
  have center (i : Family) : (timingData i).a₀ ∈ Icc (-18:ℝ) 18 := by
    have h₀ : |firstLabel i| + r ≤ 18 := by linarith [first_label_bound i]
    exact abs_le.mp ((le_add_of_nonneg_right hr.le).trans h₀)
  filter_upwards [eventually_all.mpr (fun i => separated_family hD hη hr i (center i))]
    with ε he T U t a x hf H hh htop
  choose m hm hb using fun i =>
    he i _ _ _ _ U (hf.formation i) (hf.hit i) H hh (htop i)
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image m ⟨Family.leftFast,Finset.mem_univ _⟩
  exact ⟨m j,hm j,fun i s b hs hlabel hl =>
    (hj i (Finset.mem_univ i)).trans (hb i s b hs hlabel hl)⟩

end MHDFourCusp.Regional
end
