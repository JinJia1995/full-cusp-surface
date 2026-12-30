import MHDFourCusp.HigherWeak
import MHDFourCusp.SmoothTrace

/-!
# From the highest weak derivative to all mixed derivatives

Once the pure time derivatives are available we use the earlier chart
estimates with unit scale factors. This avoids a second induction on the
label derivatives at fixed amplitude.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations PlaneRays Set Filter Topology
open Mixed (part label Local Site)
open scoped ContDiff

variable {i : Family} {U : Field} {K : Set State} {l t b r a d : ℝ}
  {q : Point} {k m N : ℕ}

theorem compact_labels {f : Scalar} (hs : ∀ a ∈ interval b d, Local f (l,a)) (N : ℕ) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ a ∈ interval b d, ∀ k ≤ N, |label k f (l,a)| ≤ I := by
  have has (k : Fin (N+1)) : ∃ I : ℝ, 0 ≤ I ∧
      ∀ a ∈ interval b d, |label k.val f (l,a)| ≤ I := by
    have hc : ContinuousOn (fun a => label k.val f (l,a)) (interval b d) :=
      fun a ha => (((hs a ha).labels k.val).here.continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    obtain ⟨I,hi⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max I 0,le_max_right _ _,fun a ha => by
      simpa only [Real.norm_eq_abs] using (hi a ha).trans (le_max_left I 0)⟩
  obtain ⟨I,hI,hh⟩ := Mixed.finite_bound has (fun _ _ _ hle h y hy => (h y hy).trans hle)
  exact ⟨I,hI,fun a ha k hk => hh ⟨k,Nat.lt_succ_of_le hk⟩ a ha⟩

theorem interval_mono (hd : d ≤ r) : interval b d ⊆ interval b r :=
  Icc_subset_Icc (by linarith) (by linarith)

namespace Band
variable (h : Band i U K l t b r)
include h

theorem smooth_v (hq : q ∈ region l t b r) : Local (amplitude i U (X U i)) q := by
  have hg : ContinuousAt (Interaction.graph (X U i)) q :=
    continuousAt_fst.prodMk (h.chart _ hq).here.continuousAt
  have hv := hg.tendsto.eventually (h.smooth q hq)
  have ho := hg.tendsto.eventually (h.live q hq).near
  have hx := h.chart q hq
  unfold Local at hx ⊢
  filter_upwards [hx,hv,ho] with z hX hU hz
  have hj := (hX.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : Point)))
  have hd := (hU.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : Point)))
  exact hj.mul ((((magnetosonicRow_smooth i hz.admissible).comp _ hU).clm_apply hd).comp _
    (contDiffAt_fst.prodMk hX))

theorem entry (hd : d ≤ r) (N : ℕ) :
    ∃ I : ℝ, 0 ≤ I ∧ ∀ a ∈ interval b d,
      Mixed.LabelEntry N I 1 (amplitude i U (X U i)) (Interaction.spacing (X U i)) l a := by
  have sub (a) (ha : a ∈ interval b d) : (l,a) ∈ region l t b r :=
    ⟨left_mem_Ico.mpr h.start,interval_mono hd ha⟩
  obtain ⟨A,hA,hv⟩ := compact_labels (fun a ha => h.smooth_v (sub a ha)) N
  obtain ⟨B,_,hj⟩ := compact_labels (fun a ha => (h.chart _ (sub a ha)).deriv (0,1)) N
  refine ⟨max A B,le_max_of_le_left hA,fun a ha => ⟨?_,fun k hk => le_max_of_le_right (hj a ha k hk)⟩⟩
  intro k hk
  rw [mul_one]
  exact le_max_of_le_left (hv a ha k hk)

theorem mixed (e : Edges i U l t b r) (hd : d < r) (k m : ℕ)
    {f : State → ℝ} (hf : PureTime.SmoothState f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ region l t b d,
      Mixed.Bounds i U (X U i) q (k+m) 1 C 1 ∧
      |part k m (f ∘ pulled U (X U i)) q| ≤ C := by
  obtain ⟨B,hB,prior⟩ := h.higher e (k+m) hd
  obtain ⟨I,hI,entry⟩ := h.entry hd.le (k+m)
  let c : Mixed.Parameters :=
    ⟨i,k+m,K,B,I,t-l,h.compact,h.oblique,hB,hI,sub_nonneg.mpr h.start.le⟩
  obtain ⟨C,hC,bounds⟩ := Mixed.uniform c
  obtain ⟨D,_,coeff⟩ := ((Mixed.cell c (q := k) (m := m) le_rfl).reg.coeff hf).top
  refine ⟨max C D,le_max_of_le_left hC,?_⟩
  rintro ⟨s,a⟩ ⟨hs,ha⟩
  have mem (y) (hy : y ∈ Icc l s) : (y,a) ∈ region l t b r :=
    ⟨⟨hy.1,hy.2.trans_lt hs.2⟩,interval_mono hd.le ha⟩
  let p : Site c := {
    U := U, X := X U i, b := 1, a := a, r := l, t := s, y := s, p := 1, ε := 1
    pos := zero_lt_one, small := le_rfl, order := le_rfl
    length := by rw [div_one]; exact sub_le_sub_right hs.2.le _
    here := right_mem_Icc.mpr hs.1
    sol := fun _ hy => h.live _ (mem _ hy)
    ray := fun _ hy => h.ray _ (mem _ hy)
    smoothU := fun _ hy => h.smooth _ (mem _ hy)
    smoothX := fun _ hy => h.chart _ (mem _ hy)
    state := fun _ hy => h.state _ (mem _ hy)
    prior := fun y hy => prior (y,a) ⟨⟨hy.1,hy.2.trans_lt hs.2⟩,ha⟩
    entry := entry a ha }
  have bound : Mixed.Bounds i U (X U i) (s,a) (k+m) 1 C 1 := bounds p
  refine ⟨bound.mono zero_le_one (le_max_left _ _),?_⟩
  have hh := coeff p
  rw [mul_one] at hh
  exact le_max_of_le_right hh

theorem row (e : Edges i U l t b r) (hd : d < r) (j : Mixed.Row) (k m : ℕ) :
    ∃ C : ℝ, ∀ q ∈ region l t b d, |part k m (Mixed.Row.obs i U (X U i) j) q| ≤ C := by
  obtain ⟨C,_,hC⟩ := h.mixed e hd k m (f := eigenvalue i) (fun _ => eigenvalue_smooth i)
  exact ⟨C*Mixed.Row.scale 1 1 j,fun q hq => (hC q hq).1 j k m le_rfl⟩

theorem state_jet (e : Edges i U l t b r) (hd : d < r) (j : Slot) (k m : ℕ) :
    ∃ C : ℝ, ∀ q ∈ region l t b d,
      |part k m (fun y => pulled U (X U i) y j) q| ≤ C := by
  obtain ⟨C,_,hC⟩ := h.mixed e hd k m (f := coord j)
    (fun _ _ => (coord j).contDiff.contDiffAt)
  exact ⟨C,fun q hq => (hC q hq).2⟩

theorem chart_jet (e : Edges i U l t b r) (hd : d < r)
    (hb : ∃ B : ℝ, ∀ q ∈ region l t b d, |X U i q| ≤ B) (k m : ℕ) :
    ∃ C : ℝ, ∀ q ∈ region l t b d, |part k m (X U i) q| ≤ C := by
  cases k with
  | succ k =>
    obtain ⟨C,hC⟩ := h.row e hd .spacing k m
    refine ⟨C,?_⟩
    intro q hq
    rw [part,Mixed.label_succ]
    exact hC q hq
  | zero =>
    cases m with
    | zero => exact hb
    | succ m =>
      obtain ⟨C,_,hC⟩ := h.mixed e hd 0 m (f := eigenvalue i) (fun _ => eigenvalue_smooth i)
      refine ⟨C,?_⟩
      intro q hq
      have he : Commuted.D (1,0) (X U i) =ᶠ[𝓝 q] eigenvalue i ∘ pulled U (X U i) :=
        (h.ray q ⟨hq.1,interval_mono hd.le hq.2⟩).flow
      change |Commuted.T (m+1) (X U i) q| ≤ _
      rw [Commuted.T_succ',Commuted.T_congr m he]
      exact (hC q hq).2

end Band
end MHDFourCusp.Terminal
end
