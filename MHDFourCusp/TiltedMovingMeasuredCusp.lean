import MHDFourCusp.TiltedMovingFace

/-!
# A jointly regular incoming cusp on the same physical development

The first two derivatives of the field are taken within the chart in
original elapsed time, two angular variables and pressure coordinate.
No value is needed beyond the first contact at any angle.
-/
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 11800
set_option synthInstance.maxHeartbeats 190000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)
open MHD.PressureRows (db)
open MHD.PressureWord.Top.Joint.Fiber
open MHD.PressureWord.Top.Joint.Collar (fixedEigen)
open FullSine (et ea)
open MHD.PressureWord.Top.Joint.Fiber.Roof (past incoming graph slab)
open scoped ContDiff

theorem measured_cusp (i : Family) (v : Budget) (ρ L M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {R δ κ K H V G Y Z J Λ A W X L₀ : ℝ} {n q n₀ : ℕ}
        {B : PressureEnergy.Box} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
        {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
        {w : Reference ε 1 R U τ a x i} {l b : Strip.Point 2} {d r : ℝ}
        {S : Angles → ℝ} {P : Angles → Divergence.Point}
        (h : CenteredPencil u (chart u w ρ) B.start i ε d v l b S P),
        HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w →
        Dilation.Measured B (chart u w ρ) w 13 L₀ →
        0 < B.start → 0 < r → Icc l b ⊆ Icc B.lo B.hi → l 0 = -r → b 0 = r →
        (∀ j : Fin 2, l j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
        let W := Roof.past S (l 0) (b 0) (S 0/4)
        let Φ := Roof.incoming S h.position
        let F := Roof.incoming S h.field
        let dF := Roof.incoming S (fderiv ℝ h.field)
        let ddF := Roof.incoming S (fderiv ℝ (fderiv ℝ h.field))
        let k := (timingData i).curvature/4
        let e := fixedEigen i
        let X := fun z => PressureRows.label (P z)
        ContDiff ℝ 11 S ∧ ContDiff ℝ 11 X ∧ ContDiff ℝ 10 h.label ∧
        ContDiffOn ℝ 11 Φ W ∧ ContDiffOn ℝ 11 F W ∧
        ContDiffOn ℝ 10 dF W ∧ ContDiffOn ℝ 9 ddF W ∧
        (∃ C : ℝ, ∀ y ∈ W,
          HasFDerivWithinAt Φ (Lifted.row (e.scaled ε) (F y)) W y ∧
          HasFDerivWithinAt F (dF y) W y ∧ HasFDerivWithinAt dF (ddF y) W y ∧
          (F y).1 p = (ε * Pressure.slope i) * (y.2.2+C) ∧
          (y.1 < S y.2.1 →
            let q := event (B.start+y.1) (Φ y) y.2.1
            q ∈ u.dom ∧ u.sol q = (F y).1 ∧ 0 < (F y).2.1.1)) ∧
        ∀ z : Angles,
          let A := h.label z
          let y := Roof.graph S (z,A)
          let x := pressureArgs (F y)
          let R := (dF y ea).1
          y ∈ W ∧ Φ y = X z ∧ F y = h.terminalState z ∧
          (F y).2.1.1 = 0 ∧ (dF y ea).2.1.1 = 0 ∧
          (dF y et).2.1.1 = -h.dStar z ∧ (dF y et).2.1.1 < 0 ∧
          (ddF y ea ea).2.1.1 = 6*h.betaStar z ∧ k ≤ (ddF y ea ea).2.1.1 ∧
          R = h.FStar z ∧ R ≠ 0 ∧ R = ε • e.vector x ∧
          R ∈ LinearMap.ker (e.M x).toLinearMap ∧
          (∀ a ∈ Ioo (l 0) (b 0),
            let v' := Roof.graph S (z,a)
            let j := (F v').2.1.1
            v' ∈ W ∧ tubeLow i k * (a-A)^2 ≤ j ∧ j ≤ tubeHigh i v * (a-A)^2 ∧
            (j = 0 ↔ a = A)) := by
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, Leading.shift i L ρ * ε < i.k/2 :=
    (show ContinuousAt (fun r : ℝ => Leading.shift i L ρ * r) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos i.k_pos)
  have hk : 0 < (timingData i).curvature/4 := div_pos (timingData i).curvature_pos (by norm_num)
  obtain ⟨C,D,_,_,profile⟩ := measured_profile i v ρ L M
  obtain ⟨B₀,_,price⟩ := v.field_bounds i
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,fee.filter_mono nhdsWithin_le_nhds,
    v.bulk i hk,v.final_spacing i hk,measured_eleven i v ρ L M,profile,price]
    with ε he small body face smooth formula pay
  intro R δ κ K H V G Y Z J Λ A W X L₀ n q n₀ B τ a x U ξ u w l b d r S P h cell low
    started hr sub left right lo up domain Φ F dF ddF k e place
  have src := (cell.fixed_source ⟨he.1,he.2.le⟩ small.le low).restrict sub
  obtain ⟨label,time,pos,field,first,second,c,physical⟩ :=
    body h started hr left right lo up src
  have longitude := (smooth h cell low started hr sub left right lo up).2.1
  refine ⟨time,longitude,label,pos,field,first,second,⟨c,?_⟩,?_⟩
  · intro y hy
    obtain ⟨der,d₁,d₂,gauge,_,read⟩ := physical _ hy
    exact ⟨der,d₁,d₂,pressure_coordinate i he.1 gauge,read⟩
  intro z m y arg col
  have valid (a) (ha : a ∈ Ioo (l 0) (b 0)) : Roof.graph S (z,a) ∈ domain := by
    have positive : 0 < S 0 / 4 := div_pos (h.duration 0).1 (by norm_num)
    exact Roof.past_iff.mpr ⟨sub_lt_self _ positive,le_rfl,ha⟩
  have value : F y = h.terminalState z := Roof.incoming_at h.field S (z,m)
  have d₁ : dF y = Roof.follow S h.label (fderiv ℝ h.field) z :=
    Roof.incoming_at _ S (z,m)
  have d₂ : ddF y = Roof.follow S h.label (fderiv ℝ (fderiv ℝ h.field)) z :=
    Roof.incoming_at _ S (z,m)
  have zero : (h.terminalState z).2.1.1 = 0 :=
    (face h started hr left right src z m (Ioo_subset_Icc_self (h.label_inside z))).2.2.mpr rfl
  have bound := pay h started hr left right lo up
  have station := h.field_stationary started (time.of_le (by decide)) lo up
    (fun _ hv => (bound _ hv).1) (fun _ hv j hj => (bound _ hv).2 j (hj.trans (by decide))) z zero
  obtain ⟨_,_,simple,_,_,_,_,_,_,fall,_,lower,_,vector,unit,_⟩ :=
    formula h cell low started hr sub left right lo up z
  have rate : (dF y et).2.1.1 = -h.dStar z := by rw [d₁,CenteredPencil.dStar,neg_neg]
  have bend : (ddF y ea ea).2.1.1 = 6*h.betaStar z := by
    rw [d₂,CenteredPencil.betaStar]
    ring
  have column : col = h.FStar z := by unfold col; rw [d₁]; rfl
  have point : arg = pressureArgs (h.terminalState z) := congrArg pressureArgs value
  refine ⟨valid _ (h.label_inside z),
    (Roof.incoming_at _ _ _).trans (h.terminal_position started z),value,
    by rw [value,zero],by rw [d₁]; exact station.1,rate,?_,bend,?_,column,?_,?_,?_,?_⟩
  · rw [rate]
    exact neg_neg_of_pos ((mul_pos (MHD.PressureWord.Top.Joint.clockFactor_pos i) he.1).trans_le fall)
  · rw [bend]
    unfold k
    linarith only [lower]
  · rw [column]
    intro bad
    rw [bad,map_zero] at unit
    exact zero_ne_one unit
  · rw [column,point]
    exact vector
  · rw [column,point,vector]
    rw [show LinearMap.ker (e.M (pressureArgs (h.terminalState z))).toLinearMap = _ from simple]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro a' ha v' j
    refine ⟨valid a' ha,?_⟩
    unfold j v' F
    rw [Roof.incoming_at]
    exact face h started hr left right src z a' (Ioo_subset_Icc_self ha)

#print axioms measured_cusp
end MHDFourCusp.Terminal.EntranceCell
end
