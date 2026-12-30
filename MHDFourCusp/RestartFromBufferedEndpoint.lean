import MHDFourCusp.PositivePrefixBufferedSlice
import MHDFourCusp.RestartRootLocal
import MHDFourCusp.RestartMaximalCriterion
import MHDFourCusp.RestartPastSeam

/-! Produce a strictly later, matching pressure prefix of the same greatest
development. Work only in intervals centered at the actual limiting
positions, and use the original pressure level throughout. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open CartesianEnergy (perturbedProblem)
open PressureRows (pressureX input jetAt label)
open PressureRows.Chart (atLong intervalRoot intervalPosition)
open PressureEnergy (Box event)
open scoped ContDiff Topology

set_option maxHeartbeats 1300000 in
theorem later_from_buffered_endpoint
    {i : Family} {ε τ δ κ H b L R L' R' η d : ℝ} {hd : 0 < δ}
    {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    {f g : PressureRows.Chart} (hSpec : Radius i κ H) (he : 0 < ε)
    (hB : 0 < (box ε τ hd).start) (hb : (box ε τ hd).start < b)
    (hd' : 0 < d) (hL : L ≤ L') (hR : R' ≤ R)
    (hEq : g.e = branch i ε) (hField : g.u = physical u)
    (hMatch : MatchingEntrance (box ε τ hd) f g)
    (hOld : ∀ s ∈ Ioo (box ε τ hd).start b,
      s ∈ physicalPrefixes (perturbedProblem ε ξ) (box ε τ hd) g)
    (hBuffer : BufferedSlice u (box ε τ hd) g b L R η)
    (hBand : ContinuedBufferedBand u b L' R')
    (hEnd : BufferedEndpoint u (box ε τ hd) g b L' R' d κ) :
    ∃ s ∈ reachedTimes u (box ε τ hd) f, b < s := by
  let B := box ε τ hd
  let c := g.e.ℓ (g.U (event B.start B.lo)) - label (event B.start B.lo)
  obtain ⟨X,_,hLim,hEnd⟩ := hEnd
  have hPosPer (j : Fin 2) : Function.Periodic g.Φ (B.shift j) := by
    obtain ⟨s,hs⟩ := exists_between hb
    obtain ⟨_,hS,_⟩ := hOld s hs
    exact hS.coordinate j
  have hSm (s : ℝ) (hs : s ∈ Ioo B.start b) (z : PressureEnergy.Space) (hz : z ∈ Icc B.lo B.hi) :
      ContinuousAt g.Φ (event s z) := by
    obtain ⟨_,hS,_⟩ := hOld s hs
    exact (hS.smooth s (right_mem_Icc.mpr hs.1.le) z hz).graph.continuousAt
  obtain ⟨Xg,hX,hPer,hAgree,hUniform⟩ := periodic_center hd hb hPosPer hSm hLim
  let Y : PressureEnergy.Space → ℝ := fun z => Xg (event b z)
  have hY : Continuous Y := hX.comp (Box.event_cont.comp (continuous_const.prodMk continuous_id))
  let G := RestartGood u g.e κ L' R'
  let C := Icc B.lo B.hi
  have hKC : IsCompact C := isCompact_Icc
  let A : ℝ × PressureEnergy.Space × ℝ → Point := fun p => atLong (event p.1 p.2.1) p.2.2
  have hA : Continuous A := atLong_continuous.comp
    ((Box.event_cont.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  have hG : IsOpen (A ⁻¹' G) := restartGood_open.preimage hA
  let F : ℝ × PressureEnergy.Space × ℝ → ℝ := fun p => g.e.ℓ (physical u (A p))
  let level : PressureEnergy.Space → ℝ := fun z => label (event b z)+c
  have hLevel : Continuous level :=
    (label.continuous.comp (Box.event_cont.comp (continuous_const.prodMk continuous_id))).add continuous_const
  obtain ⟨h₁,hh₁,_,_,hAfter⟩ := hBand
  have hbpos : 0 < b := hB.trans hb
  have hAt (z : PressureEnergy.Space) (hz : z ∈ C) :
      (b,z,Y z) ∈ A ⁻¹' G ∧ F (b,z,Y z) = level z := by
    let Z : Top.Cell B := ⟨z,hz⟩
    have hh : Y z = X Z := hAgree b Z
    obtain ⟨hXz,hIn,φ,hPatch,hF,_⟩ := hEnd Z
    have hx : X Z ∈ Icc L' R' :=
      Icc_subset_Icc (le_add_of_nonneg_right hd'.le) (sub_le_self _ hd'.le) hXz
    have hStrict : X Z ∈ Ioo L' R' :=
      ⟨(lt_add_of_pos_right L' hd').trans_le hXz.1,hXz.2.trans_lt (sub_lt_self _ hd')⟩
    let p := atLong (event b z) (X Z)
    have hp : p = FullAtlas.event b (X Z) (fun j => z j.succ) := atLong_event b _ _
    have hDt := hAfter b (left_mem_Icc.mpr (le_add_of_nonneg_right hh₁.le)) (X Z) hx (fun j => z j.succ)
    have hDom : p ∈ u.dom := by rw [hp]; exact hDt.1
    have ht : 0 < Cartesian.time 2 p := by rw [hp,FullAtlas.time_event]; exact hbpos
    have hLong : Cartesian.longitudinal 2 p ∈ Ioo L' R' := by rw [hp,FullAtlas.long_event]; exact hStrict
    have hVal := congrArg label hF
    rw [PressureRows.forward_label] at hVal
    change g.e.ℓ (u.sol p)-c = label (event b z) at hVal
    constructor
    · change atLong (event b z) (Y z) ∈ G
      rw [hh]
      have hP : 0 < pressureX g.e.ℓ (jetAt u.sol p) := hPatch.pressure_pos
      exact ⟨hDom,ht,hLong,hP,(Metric.mem_closedBall.mp hIn).trans_lt (by linarith only [hSpec.pos])⟩
    · change g.e.ℓ (physical u (atLong (event b z) (Y z))) = label (event b z)+c
      rw [hh,on_domain u hDom]
      linarith only [hVal]
  obtain ⟨r,hr,d₁,hd₁,hGood⟩ := compact_graph_window hKC hY hG (fun z hz => (hAt z hz).1)
  have hb₁ : b ∈ Ioo (b-d₁) (b+d₁) := ⟨sub_lt_self _ hd₁,lt_add_of_pos_right b hd₁⟩
  have hpress (t : ℝ) (ht : t ∈ Ioo (b-d₁) (b+d₁)) (z : PressureEnergy.Space) (hz : z ∈ C) :
      ∀ x ∈ Icc (Y z-r) (Y z+r), atLong (event t z) x ∈ G := hGood t ht z hz
  have hEndCont (z) (hz : z ∈ C) :
      ContinuousAt F (b,z,Y z-r) ∧ ContinuousAt F (b,z,Y z+r) := by
    have hh (x : ℝ) (hx : x ∈ Icc (Y z-r) (Y z+r)) : ContinuousAt F (b,z,x) := by
      obtain ⟨hD,ht,_,_,_⟩ := hpress b hb₁ z hz x hx
      have hU := ((u.smooth _ hD).contDiffAt (world_nhds ht)).congr_of_eventuallyEq (physical_germ u hD ht)
      exact g.e.ℓ.continuous.continuousAt.comp (f := fun p => physical u (A p))
        (hU.continuousAt.comp (f := A) (g := physical u) (x := (b,z,x)) hA.continuousAt)
    exact ⟨hh _ (left_mem_Icc.mpr (by linarith only [hr])),
      hh _ (right_mem_Icc.mpr (by linarith only [hr]))⟩
  have hAtCross (z) (hz : z ∈ C) : F (b,z,Y z-r) < level z ∧ level z < F (b,z,Y z+r) := by
    have hm := (restart_press_mono (hpress b hb₁ z hz)).2
    have hu : Y z ∈ Icc (Y z-r) (Y z+r) := ⟨sub_le_self _ hr.le,le_add_of_nonneg_right hr.le⟩
    rw [← (hAt z hz).2]
    exact ⟨hm (left_mem_Icc.mpr (hu.1.trans hu.2)) hu (sub_lt_self _ hr),
      hm hu (right_mem_Icc.mpr (hu.1.trans hu.2)) (lt_add_of_pos_right _ hr)⟩
  obtain ⟨d₂,hd₂,hCross⟩ := compact_graph_crossing hKC hY hLevel hEndCont hAtCross
  let k := PressureRows.Chart.mk (physical u)
    (intervalPosition (physical u) g.e c (fun v => Xg v-r) (fun v => Xg v+r)) g.e
  have hPerK (j : Fin 2) : Function.Periodic k.Φ (B.shift j) :=
    PressureRows.Chart.intervalPosition_periodic j (by rw [← hField]; exact
      (by
        obtain ⟨s,hs⟩ := exists_between hb
        obtain ⟨_,hh,_⟩ := hOld s hs
        exact hh.solution j))
      (fun p => by rw [hPer j p]) (fun p => by rw [hPer j p])
  let Δ := min d₁ (min d₂ h₁)/2
  have hΔ : 0 < Δ := half_pos (lt_min hd₁ (lt_min hd₂ hh₁))
  have hΔ₁ : Δ < d₁ := (half_lt_self (lt_min hd₁ (lt_min hd₂ hh₁))).trans_le (min_le_left _ _)
  have hΔ₂ : Δ < d₂ := (half_lt_self (lt_min hd₁ (lt_min hd₂ hh₁))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hΔ₃ : Δ < h₁ := (half_lt_self (lt_min hd₁ (lt_min hd₂ hh₁))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨a,ha,hana,hClose⟩ : ∃ a, a ∈ Ioo B.start b ∧ b-Δ < a ∧
      ∀ z : Top.Cell B, dist (X z) (g.Φ (event a z)) < r := by
    have hUni := Metric.tendstoUniformly_iff.mp hLim r hr
    have hs : ∀ᶠ a in 𝓝[<] b, a ∈ Ioo B.start b := Ioo_mem_nhdsLT hb
    have hA : ∀ᶠ a in 𝓝[<] b, a ∈ Ioo (b-Δ) b := Ioo_mem_nhdsLT (sub_lt_self b hΔ)
    exact (hs.and (hA.and hUni)).exists.imp fun a h => ⟨h.1,h.2.1.1,h.2.2⟩
  have hTT (t) (ht : t ∈ Icc a (b+Δ)) (z : Top.Cell B) :
      ∀ x ∈ Icc (Xg (event t z)-r) (Xg (event t z)+r), atLong (event t z) x ∈ G := by
    rw [hAgree t z,← hAgree b z]
    exact hpress t ⟨by linarith only [ht.1,hana,hΔ₁],by linarith only [ht.2,hΔ₁]⟩ z z.property
  have hSeam (z : PressureEnergy.Space) (hz : z ∈ C) : g.Φ =ᶠ[𝓝 (event a z)] k.Φ := by
    obtain ⟨_,hS,_⟩ := hOld a ha
    obtain ⟨c',hc'⟩ := hS.fixed_gauge
    have hv := (hc' B.start (left_mem_Icc.mpr ha.1.le) B.lo (left_mem_Icc.mpr B.sides)).self_of_nhds
    have heq : c' = c := by dsimp only [c]; rw [hv]; ring
    let Z : Top.Cell B := ⟨z,hz⟩
    have hc := hClose Z
    rw [Real.dist_eq,abs_lt] at hc
    have hInside : g.Φ (event a z) ∈ Ioo (Xg (event a z)-r) (Xg (event a z)+r) := by
      rw [hAgree a Z]
      exact ⟨by linarith only [hc.2],by linarith only [hc.1]⟩
    have hLvl : ∀ᶠ v in 𝓝 (event a z), g.e.ℓ (physical u (atLong v (g.Φ v))) = label v+c := by
      have hvg := hc' a (right_mem_Icc.mpr ha.1.le) z hz
      rw [heq] at hvg
      simpa only [PressureRows.Chart.U,PressureRows.Chart.graph,atLong,hField] using hvg
    exact (PressureRows.Chart.intervalPosition_agrees (hX.sub continuous_const).continuousAt
      (hX.add continuous_const).continuousAt (hSm a ha z hz) hInside hLvl
      (restart_press_unique_near hX (hTT a (left_mem_Icc.mpr (by linarith only [ha.2,hΔ])) Z))).symm
  have hNew (t) (ht : t ∈ Icc a (b+Δ)) (z : Top.Cell B) :
      Smooth k (event t z) ∧ ∃ d' : Development (perturbedProblem ε ξ),
        k.graph (event t z) ∈ d'.dom ∧ k.u =ᶠ[𝓝 (k.graph (event t z))] d'.sol := by
    have ht₂ : t ∈ Ioo (b-d₂) (b+d₂) :=
      ⟨by linarith only [ht.1,hana,hΔ₂],by linarith only [ht.2,hΔ₂]⟩
    have hM := restart_press_mono (hTT t ht z)
    obtain ⟨hl,hr'⟩ := hCross t ht₂ z z.property
    have hlabel : label (event b z) = label (event t z) := by
      rw [space_event b,space_event t]
      exact (FullAtlas.long_event _ _ _).trans (FullAtlas.long_event _ _ _).symm
    rw [show level z = label (event t z)+c by dsimp [level]; rw [hlabel]] at hl hr'
    have hCrossing : ∃! x, intervalRoot (physical u) g.e c (fun v => Xg v-r)
        (fun v => Xg v+r) (event t z) x := by
      apply PressureRows.Chart.intervalRoot_of_crossing (hcont := hM.1) (hmono := hM.2)
      · rw [hAgree t z,← hAgree b z]
        exact hl
      · rw [hAgree t z,← hAgree b z]
        exact hr'
      · exact sub_le_self _ hr.le |>.trans (le_add_of_nonneg_right hr.le)
    let x := k.Φ (event t z)
    have hx : intervalRoot (physical u) g.e c (fun v => Xg v-r) (fun v => Xg v+r) (event t z) x :=
      PressureRows.Chart.intervalPosition_root hCrossing
    have hp := hTT t ht z x (Ioo_subset_Icc_self hx.1)
    have hpLong : x ∈ Ioo L' R' := by
      have hpc := hp.2.2.1
      rwa [atLong_event,FullAtlas.long_event] at hpc
    have hSmooth : ContDiffAt ℝ ∞ u.sol (atLong (event t z) x) := by
      rw [atLong_event]
      by_cases htb : t < b
      · obtain ⟨_,_,hData⟩ := hBuffer.2
        exact (hData t ⟨ha.1.trans_le ht.1,htb⟩ x
          (Icc_subset_Icc hL hR (Ioo_subset_Icc_self hpLong)) (fun j => z.1 j.succ)).2.2.1
      · exact (hAfter t ⟨le_of_not_gt htb,(ht.2.trans (add_le_add_left hΔ₃.le b))⟩ x
          (Ioo_subset_Icc_self hpLong) (fun j => z.1 j.succ)).2.1
    obtain ⟨hS,hDom,hPhys⟩ := restart_press_smooth hSpec he hEq hX (hTT t ht z) hx hSmooth
    exact ⟨hS,u,hDom,hPhys⟩
  let v := timePaste a g k
  have hV : b+Δ ∈ physicalPrefixes (perturbedProblem ε ξ) B v :=
    physical_prefix_paste_new_strip (hOld a ha) ha.1 le_rfl (by linarith only [ha.2,hΔ])
      hField rfl hPerK hSeam hNew
  have hVEntry (z : PressureEnergy.Space) : SameChartGerm g v (event B.start z) := by
    have hTime : Cartesian.time 2 (event B.start z) < a := by rw [space_event,FullAtlas.time_event]; exact ha.1
    exact ⟨rfl,timePaste_left_germ g k hTime,EventuallyEq.rfl⟩
  have hMatchV : MatchingEntrance B f v := by
    refine ⟨⟨hMatch.face.time,hMatch.face.cell,?_⟩,?_,hMatch.branch⟩
    · intro z hz
      obtain ⟨_,hS,_⟩ := hOld a ha
      exact ((hVEntry z).state (hS.smooth _ (left_mem_Icc.mpr ha.1.le) z hz)).trans
        (hMatch.face.state_germ z hz)
    · intro z hz
      exact (hVEntry z).position.trans (hMatch.position z hz)
  exact ⟨b+Δ,⟨⟨v,hField,hMatchV,hV⟩⟩,lt_add_of_pos_right _ hΔ⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.later_from_buffered_endpoint
