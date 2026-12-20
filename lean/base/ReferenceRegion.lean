import SharedMargin

/-!
# A common coefficient region and two positive spacing bounds

The reference graph gives a single radius for all candidate solutions.
It keeps the graph inside the coefficient region and the spacing below
one. The delay estimate at the contact label then transfers the entrance
and side bounds, including regular slices after the reference time.
-/
namespace Cusp.StripNorm
open Set Frame Chain
open scoped ContDiff Topology

variable {ι E κ D Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [CompactSpace Ω]
  {r : D → Q ι E} {K : Set (Q ι E)} {X : ℝ → Ω → D} {e : κ → D} {t : κ}
  {t₀ Tmax tstar c rχ : ℝ} {left right : Set Ω}

set_option maxHeartbeats 1700000 in
theorem reference_region
    (hX : Continuous (Function.uncurry X)) (hr : ContDiff ℝ ∞ r)
    (inside : ∀ s ∈ Icc t₀ Tmax, ∀ z, r (X s z) ∈ interior K)
    (upper : ∀ s ∈ Icc t₀ Tmax, ∀ z, (r (X s z)).2.1.1 < 1)
    (hc : 0 < c)
    (velocity : ∀ s ∈ Icc t₀ Tmax, ∀ z, HasDerivAt (fun τ => X τ z) (e t) s)
    (hplane : ∀ s ∈ Icc t₀ Tmax, ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50)
    (hstar : tstar ∈ Icc t₀ Tmax) (z₀ : Ω) (hzero : (r (X tstar z₀)).2.1.1 = 0)
    (hs : t₀ < tstar) (hmin : ∀ z, 0 ≤ (r (X tstar z)).2.1.1)
    (lab : Ω → ℝ) (hlab : Continuous lab)
    (hpos : ∀ z, 0 < |lab z| → 0 < (r (X tstar z)).2.1.1)
    (hrχ : 0 < rχ) (edge : ∀ z ∈ left ∪ right, rχ ≤ |lab z|) :
    ∃ ρ j₀ j : ℝ, 0 < ρ ∧ 0 < j₀ ∧ 0 < j ∧
    ∀ s ∈ Icc t₀ Tmax, ∀ q : D → Q ι E, (∀ z, 0 < (q (X s z)).2.1.1) →
      (∀ z, ‖q (X s z) - r (X s z)‖ ≤ ρ) →
      (∀ z, q (X s z) ∈ K) ∧ (∀ z, (q (X s z)).2.1.1 ≤ 1) ∧
      (s = t₀ → ∀ z, j₀ ≤ (q (X s z)).2.1.1) ∧
      (∀ z ∈ left ∪ right, j ≤ (q (X s z)).2.1.1) := by
  let W := interior K ∩ {v : Q ι E | v.2.1.1 < 1}
  have hw : IsOpen W := by
    have hp : Continuous (fun v : Q ι E => v.2.1.1) := continuous_snd.fst.fst
    exact isOpen_interior.inter (isOpen_lt hp continuous_const)
  have hcont : Continuous (fun v : Q ι E × (ℝ × Ω) => v.1 + r (X v.2.1 v.2.2)) :=
    continuous_fst.add (hr.continuous.comp (hX.comp continuous_snd))
  have he : ∀ᶠ v in 𝓝 (0 : Q ι E), ∀ z ∈ Icc t₀ Tmax ×ˢ (univ : Set Ω),
      v + r (X z.1 z.2) ∈ W := by
    apply (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
    intro z hz
    refine (hcont.tendsto (0,z)).eventually (hw.mem_nhds ?_)
    simpa only [zero_add] using
      (show r (X z.1 z.2) ∈ W from ⟨inside _ hz.1 _,upper _ hz.1 _⟩)
  obtain ⟨r₁,h₁,hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  let g := fun z => (r (X tstar z)).2.1.1
  have hx : Continuous (X tstar) := hX.comp (continuous_const.prodMk continuous_id)
  have hg : Continuous g := (hr.continuous.comp hx).snd.fst.fst
  obtain ⟨j,hj,sep⟩ := label_separation hlab hg hpos (half_pos hrχ)
  let j₀ := c * (tstar-t₀) / 2
  have hj₀ : 0 < j₀ := half_pos (mul_pos hc (sub_pos.mpr hs))
  let ρ := min r₁ (min j₀ j)
  have hρ : 0 < ρ := lt_min h₁ (lt_min hj₀ hj)
  have hρ₀ : ρ ≤ j₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hρj : ρ ≤ j := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,j₀,j,hρ,hj₀,hj,?_⟩
  intro s ht q hJ hq
  have hin (z : Ω) : q (X s z) ∈ W := by
    have hm : q (X s z) - r (X s z) ∈ Metric.closedBall (0 : Q ι E) r₁ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hq z).trans (min_le_left _ _)
    simpa only [sub_add_cancel] using hball hm (s,z) ⟨ht,mem_univ _⟩
  have hd (z : Ω) : |(q (X s z)).2.1.1 - (r (X s z)).2.1.1| ≤ ρ := by
    let v := q (X s z) - r (X s z)
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans (hq z)))
  have hcontact : -ρ ≤ (r (X s z₀)).2.1.1 := by
    linarith only [hJ z₀,(abs_le.mp (hd z₀)).2]
  obtain ⟨_,early,drop⟩ := reference_delay hc hX hr velocity hplane hstar z₀ hzero s ht ρ
    hρ.le hcontact
  refine ⟨fun z => interior_subset (hin z).1,fun z => le_of_lt (hin z).2,?_,?_⟩
  · rintro rfl z
    unfold j₀ at hρ₀ ⊢
    linarith only [early hs.le z,hmin z,(abs_le.mp (hd z)).1,hρ₀]
  · intro z hz
    have hsep : 4*j ≤ (r (X tstar z)).2.1.1 :=
      sep z ((half_lt_self hrχ).trans_le (edge z hz))
    linarith only [hsep,drop z,(abs_le.mp (hd z)).1,hρj]

end Cusp.StripNorm
