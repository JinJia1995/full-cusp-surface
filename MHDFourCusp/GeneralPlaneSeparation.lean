import MHDFourCusp.GeneralPlaneRectangle

/-!
# Spacing below a graph that omits the actual singular point

The closed traces used for the physical coefficient also provide the
unique zero on the compact label band. The height function need only
be continuous. The spacing bound can depend on the height and datum.
-/
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Interaction PlaneEquations
open PlaneRays (X Background)
open Regional (Attained)
open scoped ContDiff

variable {b A δ r g E C ε t a x : ℝ} {R H : ℝ → ℝ} {i : Family}
    {U : PlaneRays.Profile} {K : Set State} {d : Localization.Profile}

theorem PlaneCusp.separation
    (h : PlaneCusp d i b E δ r g ε t C (Icc (-A) A)
      (principal d δ ε t A) U (X U i) a x)
    {w : FirstContact.Window} (left : w.left = d.time ε - δ)
    (band : w.band = Icc (d.a₀-r) (d.a₀+r))
    (test : ∀ J Y, d.Region (Icc (-A) A) E δ r ε t (principal d δ ε t A) J Y →
      FirstContact.Truncation w t (principal d δ ε t A) J)
    (hh : Continuous H) (avoid : H x < t) :
    ∃ m > (0:ℝ), ∀ s y, s ∈ Ico (d.time ε - δ) t → |y| ≤ A →
      s ≤ H (X U i (s,y)) → m ≤ spacing (X U i) (s,y) := by
  obtain ⟨J,Y,v,G,D,z,k,past,_,region,cusp,hx,_⟩ := h
  have tr := test J Y region.base
  have hy : ContinuousOn (Function.uncurry Y) (w.box t) := by
    rw [FirstContact.Window.box,left,band]
    exact region.base.closedX
  let f := fun q : ℝ × ℝ => max (J q.1 q.2) (q.1 - H (Y q.1 q.2))
  have hf : ContinuousOn f (w.box t) :=
    tr.closed.sup (continuous_fst.continuousOn.sub (hh.comp_continuousOn hy))
  have pos (q : ℝ × ℝ) (hq : q ∈ w.box t) : 0 < f q := by
    apply lt_max_iff.mpr
    rcases hq.1.2.eq_or_lt with eq|lt
    · rw [eq]
      rcases (tr.terminal_nonneg hq.2).eq_or_lt with zero|gt
      · have hq' := hq.2
        rw [band] at hq'
        rw [cusp.unique q.2 hq' zero.symm,hx]
        exact Or.inr (sub_pos.mpr avoid)
      exact Or.inl gt
    exact Or.inl (tr.positive q (tr.common ⟨⟨hq.1.1,lt⟩,hq.2⟩))
  have comp : IsCompact (w.box t) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨m,hm,low⟩ := comp.exists_forall_le' hf pos
  refine ⟨min m (w.η*w.r^2-2*w.C*w.ε^2),lt_min hm (sub_pos.mpr w.narrow),?_⟩
  intro s y hs ha ht
  have hq : (s,y) ∈ principal d δ ε t A := ⟨hs,abs_le.mp ha⟩
  have eq : J s y = spacing (X U i) (s,y) := congrFun (past.spacing s hs.2) y
  rw [← eq]
  by_cases mid : y ∈ w.band
  · have inside : (s,y) ∈ w.box t := ⟨Ico_subset_Icc_self (tr.times _ hq),mid⟩
    have le : s ≤ H (Y s y) := by rw [past.position s hs.2]; exact ht
    have same : f (s,y) = J s y :=
      max_eq_left ((sub_nonpos.mpr le).trans (tr.positive _ hq).le)
    exact (min_le_left _ _).trans ((low _ inside).trans_eq same)
  exact (min_le_right _ _).trans (tr.exterior hq mid)

theorem prior_spacing {l : ℝ} (bg : Background R U b K)
    (ht : l < t) (attain : ∀ s y, s ∈ Ico 0 t → |y| ≤ A → Attained R U i s y) :
    ∃ m > (0:ℝ), ∀ s y, s ∈ Icc 0 l → |y| ≤ A → m ≤ spacing (X U i) (s,y) := by
  let D := Icc (0:ℝ) l ×ˢ Icc (-A) A
  have comp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have att (q : Point) (hq : q ∈ D) := attain q.1 q.2
    ⟨hq.1.1,hq.1.2.trans_lt ht⟩ (abs_le.mpr hq.2)
  have sm : ContinuousOn (spacing (X U i)) D := by
    intro q hq
    have hd : ContDiffAt ℝ ∞ (X U i) q := (att q hq).travel.smooth
    exact ((hd.fderiv_right (m := 0) (by simp)).clm_apply
      (contDiffAt_const (c := ((0,1) : Point)))).continuousAt.continuousWithinAt
  have pos (q) (hq : q ∈ D) : 0 < spacing (X U i) q := by
    have he := bg.jacobian i (att q hq).below
    rw [(att q hq).inverse] at he
    exact (Real.exp_pos _).trans_eq he.symm
  obtain ⟨m,hm,low⟩ := comp.exists_forall_le' sm pos
  exact ⟨m,hm,fun s y hs hy => low (s,y) ⟨hs,abs_le.mp hy⟩⟩

def Separated (U : PlaneRays.Profile) (A : ℝ) (t x : Family → ℝ) : Prop :=
  ∀ H : ℝ → ℝ, Continuous H → (∀ i, H (x i) < t i) →
    ∃ m > (0:ℝ), ∀ i s y, s ∈ Ico 0 (t i) → |y| ≤ A →
      s ≤ H (X U i (s,y)) → m ≤ spacing (X U i) (s,y)

theorem separated {t x : Family → ℝ} (l : Family → ℝ) (bg : Background R U b K)
    (ht : ∀ i, l i < t i)
    (attain : ∀ i s y, s ∈ Ico 0 (t i) → |y| ≤ A → Attained R U i s y)
    (last : ∀ i (H : ℝ → ℝ), Continuous H → H (x i) < t i →
      ∃ m > (0:ℝ), ∀ s y, s ∈ Ico (l i) (t i) → |y| ≤ A →
        s ≤ H (X U i (s,y)) → m ≤ spacing (X U i) (s,y)) :
    Separated U A t x := by
  intro H hh avoid
  choose m hm early using fun i => prior_spacing bg (ht i) (attain i)
  choose n hn late using fun i => last i H hh (avoid i)
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (fun i => min (m i) (n i))
    ⟨Family.leftFast,Finset.mem_univ _⟩
  refine ⟨_,lt_min (hm j) (hn j),?_⟩
  intro i s y hs hy hx
  refine (hj i (Finset.mem_univ i)).trans ?_
  rcases le_total s (l i) with he|he
  · exact (min_le_left _ _).trans (early i s y ⟨hs.1,he⟩ hy)
  exact (min_le_right _ _).trans (late i s y ⟨he,hs.2⟩ hy hx)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.PlaneCusp.separation
#print axioms MHDFourCusp.MHD.General.prior_spacing
#print axioms MHDFourCusp.MHD.General.separated
