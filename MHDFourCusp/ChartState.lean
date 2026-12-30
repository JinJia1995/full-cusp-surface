import MHDFourCusp.ChartContact
import MHDFourCusp.ClosedPressure
import MHDFourCusp.PressureChange
import MHDFourCusp.Pressure

/-!
# The state equations on the closed incoming chart

Before dividing by the label derivative of the pressure, we identify
the derivative of the state on the last time slice. The equations
for the pulled-back state contain no inverse spacing. They consequently
pass to the time face by continuity.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized PlaneRays Regional Set Filter Topology
open scoped ContDiff

variable {i : Family} {U : Field} {l t b : ℝ} {q : Point}
  {ε η D r : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}

theorem unique_closed (l t b : ℝ) : UniqueDiffOn ℝ (closed l t b) :=
  (uniqueDiffOn_Ioc _ _).prod isOpen_Ioo.uniqueDiffOn

theorem on_closed {E : Type*} [TopologicalSpace E] [T2Space E] {f g : Point → E}
    (hf : ContinuousOn f (closed l t b)) (hg : ContinuousOn g (closed l t b))
    (he : EqOn f g (past l t b)) : EqOn f g (closed l t b) := by
  rintro ⟨s,y⟩ hs
  have h₀ : l < s := hs.1.1
  have h₁ : s ≤ t := hs.1.2
  have h₂ : y ∈ inner b := hs.2
  have hm : ∀ᶠ u in 𝓝[<] s, (u,y) ∈ past l t b := by
    filter_upwards [Ioo_mem_nhdsLT h₀] with u hu
    exact ⟨⟨hu.1,hu.2.trans_le h₁⟩,h₂⟩
  have hv : Tendsto (fun u => (u,y)) (𝓝[<] s) (𝓝[closed l t b] (s,y)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(show Tendsto id (𝓝[<] s) (𝓝 s) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,
        hm.mono fun _ hu => ⟨Ioo_subset_Ioc_self hu.1,h₂⟩⟩
  exact tendsto_nhds_unique_of_eventuallyEq ((hf _ hs).tendsto.comp hv)
    ((hg _ hs).tendsto.comp hv) (hm.mono fun _ hu => he hu)

theorem on_band (h : Ready ε η D r C T U τ a x) (i : Family)
    (ch : Chart i U ((timingData i).time ε - η) (τ i) (a i)) :
    MapsTo ch.state (closed ((timingData i).time ε - η) (τ i) (a i)) oblique := by
  obtain ⟨K,hK⟩ := h.band i
  rintro ⟨s,y⟩ hs
  have hy : y ∈ inner (a i) := hs.2
  have hy' : y ∈ interval (a i) 1 :=
    interval_mono (show (1:ℝ)/2 ≤ 1 by norm_num) (Ioo_subset_Icc_self hy)
  apply hK.oblique
  rcases (show s ≤ τ i from hs.1.2).eq_or_lt with he|he
  · subst s
    apply hK.compact.isClosed.mem_of_tendsto (ch.value.limit ch.start hy)
    filter_upwards [Ioo_mem_nhdsLT ch.start] with u hu
    exact hK.state (u,y) ⟨Ioo_subset_Ico_self hu,hy'⟩
  · rw [ch.value.eq (show (s,y) ∈ past _ _ _ from ⟨⟨hs.1.1,he⟩,hy⟩)]
    exact hK.state (s,y) ⟨⟨le_of_lt hs.1.1,he⟩,hy'⟩

namespace Chart

variable (ch : Chart i U l t b)

def dz (q : Point) := fderivWithin ℝ ch.state (closed l t b) q

theorem dz_smooth : ContDiffOn ℝ ∞ ch.dz (closed l t b) :=
  ch.value.smooth.fderivWithin (unique_closed _ _ _) (by simp)

theorem in_past (hq : q ∈ past l t b) :
    ch.dz q = fderiv ℝ (pulled U (X U i)) q := by
  have ho : past l t b ∈ 𝓝 q := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq
  have hs : closed l t b ∈ 𝓝 q :=
    mem_of_superset ho fun _ hz => ⟨Ioo_subset_Ioc_self hz.1,hz.2⟩
  have he : ch.state =ᶠ[𝓝 q] pulled U (X U i) := eventually_of_mem ho fun _ hz => ch.value.eq hz
  exact (fderivWithin_of_mem_nhds hs).trans he.fderiv_eq

theorem flow (hd : MapsTo ch.state (closed l t b) oblique) :
    EqOn (ch.position 0 1) (eigenvalue i ∘ ch.state) (closed l t b) := by
  refine on_closed (ch.trajectory.continuous 0 1).continuousOn
    ((show ContinuousOn (eigenvalue i) oblique from fun _ hu =>
      (eigenvalue_smooth i hu).continuousAt.continuousWithinAt).comp ch.value.smooth.continuousOn hd) ?_
  intro q hq
  rw [ch.trajectory.eq 0 1 hq,Function.comp_apply,ch.value.eq hq]
  exact (ch.ray q hq).flow.self_of_nhds

theorem state_split (hd : MapsTo ch.state (closed l t b) oblique)
    (hq : q ∈ closed l t b) :
    ch.dz q (0,1) = ch.main q • column i (ch.state q) +
      ch.position 1 0 q • ∑ j, ch.weakWave q j • column j (ch.state q) := by
  have hc (j : Family) : ContDiffOn ℝ ∞ (column j ∘ ch.state) (closed l t b) :=
    (show ContDiffOn ℝ ∞ (column j) oblique from fun _ hu =>
      (column_smooth j hu).contDiffWithinAt).comp ch.value.smooth hd
  refine on_closed (f := fun z => ch.dz z (0,1)) (g := fun z =>
    ch.main z • column i (ch.state z) +
    ch.position 1 0 z • ∑ j, ch.weakWave z j • column j (ch.state z))
    (ch.dz_smooth.clm_apply contDiffOn_const).continuousOn ?_ ?_ hq
  · refine ((ch.strong.smooth.smul (hc i)).add
      ((ch.trajectory.smooth 1 0).smul ?_)).continuousOn
    apply ContDiffOn.sum
    intro j _
    exact ((contDiff_apply ℝ ℝ j).comp_contDiffOn ch.other.smooth).smul (hc j)
  · intro z hz
    dsimp only
    rw [ch.in_past hz,ch.strong.eq hz,ch.value.eq hz,ch.trajectory.eq 1 0 hz,ch.other.eq hz]
    exact ((ch.ray z hz).state (ch.live z hz)).2

theorem label (hq : q ∈ closed l t b) :
    HasDerivAt (fun y => ch.state (q.1,y)) (ch.dz q (0,1)) q.2 := by
  have hd : HasDerivAt (fun y => (q.1,y)) (0,1) q.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hf := (ch.value.smooth.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hmaps : MapsTo (fun y => (q.1,y)) (inner b) (closed l t b) := fun _ hy => ⟨hq.1,hy⟩
  exact (hf.comp_hasDerivWithinAt q.2 hd.hasDerivWithinAt hmaps).hasDerivAt (isOpen_Ioo.mem_nhds hq.2)

theorem terminal_label (hd : MapsTo ch.state (closed l t b) oblique)
    {z : ℝ} (hc : Contact i U l t b z ch) :
    HasDerivAt (fun y => ch.state (t,y)) (ch.main (t,b) • column i (ch.state (t,b))) b := by
  have hm : (t,b) ∈ closed l t b := ⟨right_mem_Ioc.mpr ch.start,middle b⟩
  have hl := ch.label hm
  rw [ch.state_split hd hm,hc.zero,zero_smul,add_zero] at hl
  exact hl

end Chart
end MHDFourCusp.Terminal
end
