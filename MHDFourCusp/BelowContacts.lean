import MHDFourCusp.TerminalSeparation
import MHDFourCusp.SharedRay
import MHDFourCusp.PhysicalBoundary

/-!
# Spacing up to any graph lying below the four contacts

We compare rays by their initial label, even when their two upper graphs
are unordered. On the reference solution the time interval before the
terminal rectangle is compact at each fixed amplitude. On the rectangle
the only zero of the limiting spacing is excluded by the new graph.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open MHD MHD.Linearized PlaneRays PlaneFlow Filter Topology Set Family
open scoped ContDiff

variable {ε η D r B : ℝ} {C t a x : Family → ℝ}
  {T H S : ℝ → ℝ} {U V : PlaneRays.Profile} {i : Family} {K : Set State}

theorem PlaneFormation.background (h : PlaneFormation ε η D r C T U t a x) :
    Background T U 1 GraphRestart.safe :=
  h.regular.background (fun i _ hu => GraphRestart.safe_speed hu i) h.safe

theorem PlaneFormation.start (h : PlaneFormation ε η D r C T U t a x) (i : Family) :
    (timingData i).time ε-η < t i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hr,_⟩ := h.formation i
  exact hr.base.start

theorem PlaneFormation.early_min (h : PlaneFormation ε η D r C T U t a x) (i : Family) :
    ∃ m > (0:ℝ), ∀ s b, s ∈ Icc 0 ((timingData i).time ε-η) →
      |b| ≤ 18 → m ≤ Interaction.spacing (X U i) (s,b) := by
  let A := Icc (0:ℝ) ((timingData i).time ε-η) ×ˢ Icc (-18:ℝ) 18
  have hc : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have hz : (0,0) ∈ A := ⟨⟨le_rfl,(by norm_num : (0:ℝ) ≤ 73).trans (h.late i)⟩,
    by norm_num⟩
  have att (q : Point) (hq : q ∈ A) := h.attained i q.1 q.2
    ⟨hq.1.1,hq.1.2.trans_lt (h.start i)⟩ (abs_le.mpr hq.2)
  have hs : ContinuousOn (Interaction.spacing (X U i)) A := by
    intro q hq
    have hd : ContDiffAt ℝ ∞ (X U i) q := (att _ hq).travel.smooth
    exact ((hd.fderiv_right (m := 0) (by simp)).clm_apply
      (contDiffAt_const (c := ((0,1) : Point)))).continuousAt.continuousWithinAt
  obtain ⟨q,hq,hmin⟩ := hc.exists_isMinOn ⟨_,hz⟩ hs
  have he := h.background.jacobian i (att q hq).below
  rw [(att q hq).inverse] at he
  exact ⟨_,(Real.exp_pos _).trans_eq he.symm,fun s b hl hb =>
    hmin (show (s,b) ∈ A from ⟨hl,abs_le.mp hb⟩)⟩

def Nondegenerate (U : PlaneRays.Profile) (t x : Family → ℝ) : Prop :=
  ∀ H : ℝ → ℝ, Continuous H → (∀ i, H (x i) < t i) →
    ∃ m > (0:ℝ), ∀ i s b, s ∈ Ico 0 (t i) → |b| ≤ 18 →
      s ≤ H (X U i (s,b)) → m ≤ Interaction.spacing (X U i) (s,b)

theorem nondegenerate (hD : 0 ≤ D) (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1)
    (C : Family → ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U t a x,
      PlaneFormation ε η D r C T U t a x → Nondegenerate U t x := by
  filter_upwards [terminal_separation hD hη hr hr' C] with ε ht T U t a x h H hc hv
  obtain ⟨d,hd,hl⟩ := ht T U t a x h H hc hv
  choose m hm hb using h.early_min
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image m ⟨Family.leftFast,Finset.mem_univ _⟩
  refine ⟨min d (m j),lt_min hd (hm j),?_⟩
  intro i s b hs ha hx
  rcases le_total ((timingData i).time ε-η) s with he|he
  · exact (min_le_left _ _).trans (hl i s b ⟨he,hs.2⟩ ha hx)
  · exact (min_le_right _ _).trans ((hj i (Finset.mem_univ i)).trans (hb i s b ⟨hs.1,he⟩ ha))

theorem attained_of_label (bg : Background T U 1 K)
    (i : Family) {z : Point} (hz : Below T z) : Attained T U i z.1 (α U i z) := by
  have ht := (bg.velocity i).travel hz
  have hx : X U i (z.1,α U i z) = z.2 := (bg.velocity i).at_end hz
  exact ⟨by rw [hx]; exact hz,by rw [hx],by rw [hx]; exact ht,bg.characteristic i hz⟩

def Before (T : ℝ → ℝ) (U : PlaneRays.Profile) (t : Family → ℝ) :=
  ∀ z, Below T z → ∀ i, |α U i z| ≤ 18 → z.1 < t i

theorem PlaneFormation.label_time (h : PlaneFormation ε η D r C T U t a x)
    (hc : Before T U t) (v : Regular S V ε) (bg : Background S V 1 K)
    {z : Point} (hz : Below S z) (ht : z.1 < max (T z.2) (t rightFast))
    (i : Family) (ha : |α V i z| ≤ 18) : z.1 < t i := by
  rcases lt_max_iff.mp ht with hl|hl
  · have hz' : Below T z := ⟨hz.1,hl⟩
    rw [bg.label_eq h.background hz hz' (fun b => (v.datum.initial b).trans
      (h.regular.datum.initial b).symm) i] at ha
    exact hc _ hz' _ ha
  · by_cases hi : i = rightFast
    · rwa [hi]
    exact hl.trans (h.endpoints.separation.first hi)

/-- A bound only on the open subgraph suffices. The last interpolation
parameter is reached using the uniform gain from below. -/
theorem Control.reach_open (c : Control ε K B) (h₀ : Reach ε (fun _ => 1))
    (hf : ContDiff ℝ ∞ H) (hs : Slope H) (hp : ∀ y, 0 < H y)
    (ht : ∃ b D, ∀ y, D ≤ |y| → H y = b) (hi : ∀ y, H y < horizon/ε)
    {m : ℝ} (hm : 0 < m)
    (low : ∀ S V, Regular S V ε → (∀ y, S y ≤ horizon/ε) →
      ∀ z, Below S z → z.1 < H z.2 → Enough V m z) : Reach ε H := by
  obtain ⟨_,_,tail⟩ := ht
  have flat := deriv_flat_of_tail tail
  obtain ⟨v,hv,hmin,_⟩ := paths_small_constant hf hs flat hp zero_lt_one
  let a := v/2
  have ha : 0 < a := half_pos hv.1
  have hv' : a < 1 := (half_lt_self hv.1).trans hv.2
  have hle (x) : a < H x := (half_lt_self hv.1).trans_le (hmin x)
  obtain ⟨L,M,hl,hM,p⟩ := paths_from_constant hf hs flat ha (fun x => (hle x).le)
  let P := interpolate (fun _ => a) H
  have hstart : Reach ε (P 0) := by
    simpa [P] using (h₀.down (S := fun _ => a) (fun _ => hv'.le))
  obtain ⟨u,f⟩ := front hstart (fun _ _ => interpolate_mono (fun x => (hle x).le))
  obtain ⟨d,hd,gain⟩ := c.gain p hl.le hm
  have step (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) (h : Reach ε (P s)) :
      Reach ε (fun y => P s y + d) := by
    have lt (y) : P s y < H y := by
      have hmul := mul_lt_mul_of_pos_right hs.2 (sub_pos.mpr (hle y))
      change a + s*(H y-a) < H y
      linarith
    obtain ⟨S,V,hv,hb,hi'⟩ := h.cap (div_pos horizon_pos c.pos)
      (fun y => (lt y).trans (hi y))
    have hss := Ico_subset_Icc_self hs
    exact gain s hss S V hv hb hi' (fun y => low S V hv hb (P s y,y)
      ⟨(p.positive s hss y).le,hi' y⟩ (lt y))
  have hpos := f.positive p hM hd (step 0 (left_mem_Ico.mpr zero_lt_one) hstart)
  have hstop := (f.close p hpos hM hd (fun s h =>
    step s ⟨h.1,h.2.trans_le f.member.2⟩ (f.before s h))).2
  simpa [P] using hstop

theorem PlaneFormation.horizon_bound (h : PlaneFormation ε η D r C T U t a x) (y : ℝ) :
    T y < horizon/ε := by
  obtain ⟨_,_,_,S,_,_,_,he,hs⟩ := h.geometry
  rw [he,unionTop]
  obtain ⟨j,hj,hmax⟩ := Finset.univ.exists_max_image (fun i => S i y)
    ⟨rightFast,Finset.mem_univ _⟩
  apply lt_of_le_of_lt _ ((hs j).2.2.lt_horizon y)
  exact Finset.sup'_le _ _ (fun i hi => hmax i hi)

/-- A continuous spacelike graph can be reached past the first complete
slice as long as it remains under the union of that slice and the old
top, and stays below all four singular events. -/
theorem PlaneFormation.reach (h : PlaneFormation ε η D r C T U t a x) (hr : r ≤ 1)
    (c : Control ε K B) (h₀ : Reach ε (fun _ => 1))
    (hc : Before T U t) (nd : Nondegenerate U t x)
    (hf : ContDiff ℝ ∞ H) (hs : Slope H) (hp : ∀ y, 0 < H y)
    (ht : ∃ b D, ∀ y, D ≤ |y| → H y = b)
    (hu : ∀ y, H y ≤ max (T y) (t rightFast)) (hx : ∀ i, H (x i) < t i) :
    Reach ε H := by
  obtain ⟨m,hm,low⟩ := nd H hf.continuous hx
  have time : t rightFast < horizon/ε := by
    rw [← h.regular.top_eq (h.hit rightFast).singular (h.incoming hr rightFast)]
    exact h.horizon_bound _
  have bound (y) := (hu y).trans_lt (max_lt (h.horizon_bound y) time)
  apply c.reach_open h₀ hf hs hp ht bound hm
  intro S V v hb z hz hl _ i hi
  have bg := (c.estimate _ _ v hb).bg
  have h₁ := h.label_time hc v bg hz (hl.trans_le (hu _)) i hi
  have k := h.attained i _ _ ⟨hz.1,h₁⟩ hi
  have k' := attained_of_label bg i hz
  have he := k.same_position_of_regular k' h.background bg h.regular v
  have hx' : X U i (z.1,α V i z) = z.2 := he.trans ((bg.velocity i).at_end hz)
  exact (low i _ _ ⟨hz.1,h₁⟩ hi (by rw [hx']; exact hl.le)).trans_eq
    (k.same_spacing_of_regular k' h.background bg h.regular v)

end MHDFourCusp.Regional
end
