import MHDFourCusp.TiltedMovingExtension
import MHDFourCusp.TiltedMovingGauge
import MHDFourCusp.TiltedMovingParameters

/-!
# The closed incoming chart and its first two physical derivatives

Work with one fixed supported pencil. The position map and the
packed field extend jointly in time, both angles and the pressure
label. All derivatives here are computed in the original variables.
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9950
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open FullAtlas (event)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Roof (Base terminal inset attach closedStrip openStrip below slab past incoming)
open scoped ContDiff

variable {ε t₀ κ c k A r B : ℝ} {q₀ : Chart} {a b : Strip.Point 2}
    {i : Family} {w : Budget} {T : Angles → ℝ} {Y : Angles → Point}
    {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}

namespace CenteredPencil
variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

theorem bulk_field
    (g : ContDiff ℝ 11 T)
    (sm : ∀ v ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field v)
    (pay : ∀ v ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 12 →
        ‖iteratedFDeriv ℝ j h.field v‖ ≤ B) :
    let S := past T (a 0) (b 0) (T 0/4)
    let F := Roof.incoming T h.field
    let dF := Roof.incoming T (fderiv ℝ h.field)
    let ddF := Roof.incoming T (fderiv ℝ (fderiv ℝ h.field))
    ContDiffOn ℝ 11 F S ∧ ContDiffOn ℝ 10 dF S ∧ ContDiffOn ℝ 9 ddF S ∧
    ∀ v ∈ S, HasFDerivWithinAt F (dF v) S v ∧ HasFDerivWithinAt dF (ddF v) S v := by
  intro S F dF ddF
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have sm₁ (v) (hv : v ∈ below T (a 0) (b 0)) : ContDiffAt ℝ ∞ (fderiv ℝ h.field) v :=
    (sm v hv).fderiv_right (by simp)
  have sm₂ (v) (hv : v ∈ below T (a 0) (b 0)) :
      ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ h.field)) v :=
    (sm₁ v hv).fderiv_right (by simp)
  have pay₁ (v) (hv : v ∈ below T (a 0) (b 0)) (j : ℕ) (hj : j ≤ 11) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ h.field) v‖ ≤ B := by
    rw [norm_iteratedFDeriv_fderiv]
    exact pay _ hv _ (Nat.succ_le_succ hj)
  have pay₂ (v) (hv : v ∈ below T (a 0) (b 0)) (j : ℕ) (hj : j ≤ 10) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ (fderiv ℝ h.field)) v‖ ≤ B := by
    rw [norm_iteratedFDeriv_fderiv]
    exact pay₁ _ hv _ (Nat.succ_le_succ hj)
  have jet := Roof.incoming_jet 10 hτ h.floor g sm pay
  have jet₁ := Roof.incoming_jet 9 hτ h.floor (g.of_le (by decide)) sm₁ pay₁
  have jet₂ := Roof.attach_smooth 9 hτ h.floor (g.of_le (by decide)) sm₂ pay₂
  exact ⟨jet.1,jet₁.1,Roof.incoming_smooth (g.of_le (by decide)) jet₂,
    fun v hv => ⟨jet.2 v hv,jet₁.2 v hv⟩⟩

end CenteredPencil

theorem Budget.bulk (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      let S := past T (a 0) (b 0) (T 0/4)
      let Φ := Roof.incoming T h.position
      let F := Roof.incoming T h.field
      let dF := Roof.incoming T (fderiv ℝ h.field)
      let ddF := Roof.incoming T (fderiv ℝ (fderiv ℝ h.field))
      ContDiff ℝ 10 h.label ∧ ContDiff ℝ 11 T ∧
      ContDiffOn ℝ 11 Φ S ∧ ContDiffOn ℝ 11 F S ∧
      ContDiffOn ℝ 10 dF S ∧ ContDiffOn ℝ 9 ddF S ∧
      ∃ C : ℝ, ∀ v ∈ S,
        HasFDerivWithinAt Φ (Lifted.row q₀.e (F v)) S v ∧
        HasFDerivWithinAt F (dF v) S v ∧ HasFDerivWithinAt dF (ddF v) S v ∧
        q₀.e.ℓ (F v).1 = v.2.2+C ∧ (symbols q₀.e).RegularAt (F v) ∧
        (v.1 < T v.2.1 →
          let p := event (t₀+v.1) (Φ v) v.2.1
          p ∈ u.dom ∧ u.sol p = (F v).1 ∧ 0 < (F v).2.1.1) := by
  obtain ⟨B,_,price⟩ := w.field_bounds i
  filter_upwards [price,w.time_regular i hk,w.final_range i] with ε cost clock range
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src S Φ F dF ddF
  obtain ⟨label,reg,_⟩ := clock h hr left right lo up src
  obtain ⟨C,init⟩ := src.offset
  have pay := cost h started hr left right lo up
  have sm (v) (hv : v ∈ below T (a 0) (b 0)) := (pay v hv).1
  have bound (v) (hv : v ∈ below T (a 0) (b 0)) := (pay v hv).2
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have read (v) (hv : v ∈ below T (a 0) (b 0)) := h.interior_read started src init hv
  have actual (x) (hx : x ∈ slab (a 0) (b 0)) :
      Tendsto (fun r => h.position (inset T r x)) (𝓝[<] 0) (𝓝 (terminal T h.position x)) ∧
      (symbols q₀.e).RegularAt (terminal T h.field x) ∧
      q₀.e.ℓ (terminal T h.field x).1 = x.2+C := by
    obtain ⟨y,lab,phase⟩ := angle_label_at lo up
      (show x.2 ∈ Icc (a 0) (b 0) from Ioo_subset_Icc_self hx) x.1
    obtain ⟨W,Z,R,H,tr⟩ := (h.sheet x.1).dynamics.cusp
    have key := h.trial_trace x.1 tr
    obtain ⟨_,match₀,lim⟩ := h.terminal_matches started x.1 phase key
    have check := (range (h.trial x.1) y (Z y) (key.packed.tendsto_at y)).2
    have pressure : q₀.e.ℓ (Z y).1 = y.val 0+C := by
      have seq := (q₀.e.ℓ.continuous.tendsto (Z y).1).comp
        ((continuous_fst.tendsto (Z y)).comp (key.packed.tendsto_at y))
      apply tendsto_nhds_unique seq
      apply tendsto_const_nhds.congr'
      filter_upwards [Ico_mem_nhdsLT (h.trial x.1).pos] with s hs
      exact ((h.trial x.1).offset src init hs y).symm
    rw [(h.trial x.1).row,← match₀,lab] at check
    rw [← match₀,lab] at pressure
    rw [lab] at lim
    exact ⟨lim,check,pressure⟩


  let W := closedStrip (a 0) (b 0) (T 0/4)
  have onW (y) (hy : y ∈ W) :
      (symbols q₀.e).RegularAt (attach T h.field y) ∧
      q₀.e.ℓ (attach T h.field y).1 = y.2.2+C := by
    by_cases ht : y.1 < 0
    · have live := Roof.place_mem h.floor (a := a 0) (b := b 0)
        (x := y) ⟨⟨hy.1.1,ht⟩,hy.2⟩
      obtain ⟨_,val,unit,_,safe⟩ := read _ live
      have angle : (Roof.place T y).2 = y.2 := by simp [Roof.place,Roof.inset_eq]
      rw [val,angle] at unit
      rw [attach,if_pos ht]
      exact ⟨safe,unit⟩
    · rw [attach,if_neg ht]
      exact (actual _ hy.2).2
  have body := Roof.attach_smooth 11 hτ h.floor reg sm bound
  let L : X → X →L[ℝ] ℝ := Lifted.row q₀.e ∘ attach T h.field
  have regular : ContDiffOn ℝ 10 L W := by
    intro y hy
    exact ((Lifted.row_smooth (onW y hy).1).of_le (by decide : (10:WithTop ℕ∞) ≤ ∞)).comp_contDiffWithinAt
      y ((body.of_le (by decide : (10:WithTop ℕ∞) ≤ 11)) y hy)
  have pos := Roof.incoming_step 10 h.floor reg
    (fun _ hv => h.position_deriv started lo up reg.continuous hv)
    (fun _ hx => (actual _ hx).1) regular
    (fun y hy => congrArg (Lifted.row q₀.e) (show attach T h.field y = _ from if_pos hy.1.2))
  obtain ⟨field,first,second,jet⟩ := h.bulk_field reg sm bound
  refine ⟨label,reg,pos.1,field,first,second,C,?_⟩
  intro v hv
  have side := onW (Roof.since T v) hv
  refine ⟨pos.2 _ hv,(jet _ hv).1,(jet _ hv).2,side.2,side.1,?_⟩
  intro ht p
  have live := Roof.past_iff.mp hv
  have inside : v ∈ below T (a 0) (b 0) :=
    ⟨(sub_pos.mpr (h.floor v.2.1)).trans live.1,ht,live.2.2⟩
  obtain ⟨mem,val,_,positive,_⟩ := read v inside
  unfold p Φ F
  rw [Roof.incoming_eq _ ht,Roof.incoming_eq _ ht]
  exact ⟨mem,val,positive⟩

#print axioms CenteredPencil.bulk_field
#print axioms Budget.bulk
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
