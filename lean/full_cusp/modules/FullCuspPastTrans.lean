import FullCuspBoundary

namespace Cusp.FullBoundary
open Set Filter Cartesian FullAtlas MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {E : Type} {B : E → Set (Space n)} {v : Space n → E}
  {γ η : ℝ → Space n} {a b c L : ℝ} {r q p : Space n}

private theorem almost_away (a : ℝ) : ∀ᵐ t : ℝ, t ≠ a := by
  rw [ae_iff]
  simpa only [not_ne_iff] using (measure_singleton (μ := volume) a)

/-- Bounded velocities rule out loss of absolute continuity at the
open end. This is necessary before attaching a new arc there. -/
theorem Arc.closed_ac (h : Arc B v γ a b) (cc : ContinuousOn γ (Icc a b))
    (bound : ∀ t ∈ Ioc a b, ∀ w ∈ B (v (γ t)), ‖w‖ ≤ L)
    (r s : ℝ) (hr : a ≤ r) (hrs : r ≤ s) (hs : s ≤ b) :
    IntervalIntegrable (deriv γ) volume r s ∧ γ s - γ r = ∫ t in r..s, deriv γ t := by
  have int : IntervalIntegrable (deriv γ) volume r s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
    have major : IntegrableOn (fun _ => L) (Ioc r s) volume :=
      integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
    apply Integrable.mono' major (aestronglyMeasurable_deriv γ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae h.speed,
      ae_restrict_of_ae (almost_away b)] with t ht hv nt
    have ht' : t ∈ Ioo a b := ⟨hr.trans_lt ht.1,lt_of_le_of_ne (ht.2.trans hs) nt⟩
    exact bound t ⟨ht'.1,ht'.2.le⟩ _ (hv ht')
  refine ⟨int,?_⟩
  rcases hrs.eq_or_lt with rfl|hr'
  · simp
  have hi := intervalIntegral.continuousOn_primitive_interval' int (right_mem_uIcc (a := r))
  rw [uIcc_of_le hrs] at hi
  have reach : 𝓝[>] r ≤ 𝓝[Icc r s] r :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioc_mem_nhdsGT hr') Ioc_subset_Icc_self))
  have hc := (cc.mono (Icc_subset_Icc hr hs) r (left_mem_Icc.mpr hrs)).tendsto.mono_left reach
  have hc' := (hi r (left_mem_Icc.mpr hrs)).tendsto.mono_left reach
  rw [intervalIntegral.integral_symm s r]
  apply tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.sub hc) hc'.neg
  filter_upwards [Ioc_mem_nhdsGT hr'] with t ht
  exact (h.ac t s (hr.trans_lt ht.1) ht.2 hs).2.trans (intervalIntegral.integral_symm s t)

theorem Arc.closed_speed_bound (h : Arc B v γ a b) (cc : ContinuousOn γ (Icc a b))
    (bound : ∀ t ∈ Ioc a b, ∀ w ∈ B (v (γ t)), ‖w‖ ≤ L)
    {r s : ℝ} (hr : a ≤ r) (hrs : r ≤ s) (hs : s ≤ b) :
    dist (γ s) (γ r) ≤ L * (s-r) := by
  have hderiv : ∀ᵐ t : ℝ, t ∈ uIoc r s → ‖deriv γ t‖ ≤ L := by
    rw [uIoc_of_le hrs]
    filter_upwards [almost_away b,h.speed] with t ht hv hi
    have ht' : t ∈ Ioo a b := ⟨hr.trans_lt hi.1,lt_of_le_of_ne (hi.2.trans hs) ht⟩
    exact bound t ⟨ht'.1,ht'.2.le⟩ _ (hv ht')
  rw [dist_eq_norm,(h.closed_ac cc bound r s hr hrs hs).2]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hrs)] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hderiv

private theorem same_interior_ac (hab : a ≤ b) (same : ∀ t ∈ Ioo a b, η =ᶠ[𝓝 t] γ)
    (ha : η a = γ a) (hb : η b = γ b)
    (h : IntervalIntegrable (deriv γ) volume a b ∧ γ b - γ a = ∫ t in a..b, deriv γ t) :
    IntervalIntegrable (deriv η) volume a b ∧ η b - η a = ∫ t in a..b, deriv η t := by
  have eq : deriv γ =ᶠ[ae (volume.restrict (uIoc a b))] deriv η := by
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (almost_away b)] with t ht nut
    exact (same t ⟨ht.1,lt_of_le_of_ne ht.2 nut⟩).deriv_eq.symm
  rw [ha,hb,h.2]
  exact ⟨h.1.congr eq,intervalIntegral.integral_congr_ae_restrict eq⟩

theorem Arc.join (hγ : Arc B v γ a b) (hη : Arc B v η b c)
    (cg : ContinuousOn γ (Icc a b)) (cc : ContinuousOn η (Icc b c))
    (bound : ∀ t ∈ Ioc b c, ∀ w ∈ B (v (η t)), ‖w‖ ≤ L)
    (eq : γ b = η b) (hab : a < b) (hbc : b < c) :
    Arc B v (fun t => if t ≤ b then γ t else η t) a c ∧
    ContinuousOn (fun t => if t ≤ b then γ t else η t) (Icc a c) := by
  let f := fun t => if t ≤ b then γ t else η t
  have left {t} (ht : t ≤ b) : f t = γ t := if_pos ht
  have right {t} (ht : b ≤ t) : f t = η t := by
    rcases ht.eq_or_lt with rfl|hlt
    · exact (left le_rfl).trans eq
    exact if_neg (not_le.mpr hlt)
  have left' {t} (ht : t < b) : f =ᶠ[𝓝 t] γ :=
    eventually_of_mem (gt_mem_nhds ht) (fun _ h => left (le_of_lt h))
  have right' {t} (ht : b < t) : f =ᶠ[𝓝 t] η :=
    eventually_of_mem (lt_mem_nhds ht) (fun _ h => right (le_of_lt h))
  have first {r s : ℝ} (hr : a < r) (hrs : r ≤ s) (hs : s ≤ b) :
      IntervalIntegrable (deriv f) volume r s ∧ f s - f r = ∫ t in r..s, deriv f t :=
    same_interior_ac hrs (fun _ ht => left' (ht.2.trans_le hs))
      (left (hrs.trans hs)) (left hs) (hγ.ac r s hr hrs hs)
  have last {r s : ℝ} (hr : b ≤ r) (hrs : r ≤ s) (hs : s ≤ c) :
      IntervalIntegrable (deriv f) volume r s ∧ f s - f r = ∫ t in r..s, deriv f t :=
    same_interior_ac hrs (fun _ ht => right' (hr.trans_lt ht.1))
      (right hr) (right (hr.trans hrs)) (hη.closed_ac cc bound r s hr hrs hs)
  have join : ContinuousOn f (Icc a c) := by
    rw [← Icc_union_Icc_eq_Icc hab.le hbc.le]
    exact ContinuousOn.union_isClosed isClosed_Icc isClosed_Icc
      (cg.congr (fun _ ht => left ht.2)) (cc.congr (fun _ ht => right ht.1))
  change Arc B v f a c ∧ ContinuousOn f (Icc a c)
  refine ⟨⟨join.mono Ioc_subset_Icc_self,?_,?_,?_⟩,join⟩
  · intro t ht
    rcases le_or_gt t b with lo|hi
    · rw [left lo,hγ.time_eq t ⟨ht.1,lo⟩]
    · rw [right hi.le,hη.time_eq t ⟨hi,ht.2⟩]
  · intro r s hr hrs hs
    rcases le_or_gt s b with lo|hi
    · exact first hr hrs lo
    rcases le_or_gt b r with lo|hi'
    · exact last lo hrs hs
    obtain ⟨I₁,h₁⟩ := first hr hi'.le le_rfl
    obtain ⟨I₂,h₂⟩ := last le_rfl hi.le hs
    refine ⟨I₁.trans I₂,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals I₁ I₂,← h₁,← h₂]
    abel
  · filter_upwards [hγ.speed,hη.speed,almost_away b] with t hg he hb ht
    rcases lt_or_gt_of_ne hb with lo|hi
    · rw [(left' lo).deriv_eq,left lo.le]
      exact hg ⟨ht.1,lo⟩
    · rw [(right' hi).deriv_eq,right hi.le]
      exact he ⟨hi,ht.2⟩

theorem Arc.suffix_past (hγ : Arc B v γ a (time n p)) (ha : 0 ≤ a)
    (cc : ContinuousOn γ (Icc a (time n p))) (hb : γ (time n p) = p)
    {t : ℝ} (ht : t ∈ Ioc a (time n p)) : γ t ∈ past B v p := by
  rcases ht.2.eq_or_lt with eq|lt
  · exact Or.inl (eq ▸ hb)
  exact Or.inr ⟨γ,t,ha.trans ht.1.le,lt,rfl,hb,hγ.time_eq t ht,
    cc.mono (Icc_subset_Icc_left ht.1.le),hγ.transfer ht.1.le (fun _ _ => rfl)⟩

/-- A bound on the final past is sufficient for concatenation. No
bound is required along the added arc to the earlier point. -/
theorem past_trans (bound : ∀ x ∈ past B v p, ∀ w ∈ B (v x), ‖w‖ ≤ L)
    (hr : r ∈ past B v q) (hq : q ∈ past B v p) : r ∈ past B v p := by
  rcases hq with rfl|⟨η,b,hn,hbc,he,hp,hb,cc,hη⟩
  · exact hr
  have timeq : time n q = b := he ▸ hb
  rcases hr with rfl|⟨γ,a,ha,hab,hs,hq,ht,cg,hγ⟩
  · exact Or.inr ⟨η,b,hn,hbc,he,hp,hb,cc,hη⟩
  rw [timeq] at hab hq cg hγ
  have safe : ∀ t ∈ Ioc b (time n p), ∀ w ∈ B (v (η t)), ‖w‖ ≤ L :=
    fun _ h => bound _ (hη.suffix_past hn cc hp h)
  obtain ⟨arc,cont⟩ := hγ.join hη cg cc safe (hq.trans he.symm) hab hbc
  exact Or.inr ⟨_,a,ha,hab.trans hbc,by simpa only [if_pos hab.le] using hs,
    by simpa only [if_neg (not_le.mpr hbc)] using hp,by simpa only [if_pos hab.le] using ht,
    cont,arc⟩

#print axioms past_trans
end
end Cusp.FullBoundary

