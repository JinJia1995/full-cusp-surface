import MHDFourCusp.TiltedMovingPacked

/-!
# Entry-to-contact price of physical jets

An ordinary physical vertical line has length at most 2 ε^50.
All derivative slots are taken before passing to the terminal graph.
The positive-time germ agrees at entry with the prescribed pressure
inverse. No extension to negative elapsed times is used for the
common field itself.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullSine (X et)
open PressureRows (Chart)
open Roof (Base terminal inset below slab)
open scoped ContDiff

namespace Roof

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b C τ : ℝ}
    {T : Angles → ℝ} {x : Base} {f : X → E}

theorem vertical_price {t : ℝ} (ht : 0 < t) (B : ℝ) (hB : 0 ≤ B) {p q : E}
    (d : ∀ r ∈ Ioo 0 t, DifferentiableAt ℝ f (r,x) ∧ ‖fderiv ℝ f (r,x)‖ ≤ B)
    (lo : Tendsto (fun r => f (r,x)) (𝓝[>] 0) (𝓝 p))
    (hi : Tendsto (fun r => f (r,x)) (𝓝[<] t) (𝓝 q)) : ‖q-p‖ ≤ B*t := by
  apply le_of_tendsto ((hi.sub tendsto_const_nhds).norm)
  filter_upwards [Ioo_mem_nhdsLT ht] with v hv
  apply le_of_tendsto ((tendsto_const_nhds.sub lo).norm)
  filter_upwards [Ioo_mem_nhdsGT hv.1] with u hu
  have step (s) (hs : s ∈ Icc u v) := d s
    ⟨hu.1.trans_le hs.1,hs.2.trans_lt hv.2⟩
  have path (s : ℝ) : HasDerivAt (fun r => ((r,x) : X)) et s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s x)
  have along (s) (hs : s ∈ Icc u v) :
      HasDerivAt (fun r => f (r,x)) (fderiv ℝ f (s,x) et) s :=
    (step s hs).1.hasFDerivAt.comp_hasDerivAt s (path s)
  have inc := (convex_Icc (𝕜 := ℝ) u v).norm_image_sub_le_of_norm_deriv_le
    (f := fun r => f (r,x)) (C := B)
    (fun s hs => (along s hs).differentiableAt)
    (fun s hs => by
      rw [(along s hs).deriv]
      refine ((fderiv ℝ f (s,x)).le_opNorm et).trans ?_
      simpa [et,Prod.norm_def] using (step s hs).2)
    (left_mem_Icc.mpr hu.2.le) (right_mem_Icc.mpr hu.2.le)
  rw [Real.norm_eq_abs (v-u),abs_of_nonneg (sub_nonneg.mpr hu.2.le)] at inc
  exact inc.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self v hu.1.le).trans hv.2.le) hB)

theorem shift_limit {G : Type} [TopologicalSpace G] {u : G} {t : ℝ} {g : ℝ → G}
    (h : Tendsto (fun r => g (t+r)) (𝓝[<] 0) (𝓝 u)) :
    Tendsto g (𝓝[<] t) (𝓝 u) := by
  have backward : Tendsto (fun r : ℝ => r-t) (𝓝[<] t) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa only [sub_self] using
        ((show Tendsto (fun r : ℝ => r) (𝓝[<] t) (𝓝 t) from
          tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_neg.mpr (show r < t from hr)
  exact (h.comp backward).congr' (Eventually.of_forall fun r =>
    congrArg g (show t+(r-t) = r by abel))

theorem jet_smooth {v : X} (sm : ContDiffAt ℝ ∞ f v) (j : ℕ) :
    ContDiffAt ℝ ∞ (iteratedFDeriv ℝ j f) v :=
  sm.iteratedFDeriv_right (WithTop.coe_le_coe.mpr (le_top (a := (⊤ : ℕ∞) + (j : ℕ∞))))

theorem from_entry [CompleteSpace E] (hτ : 0 < τ) (lo : ∀ z, τ < T z)
    (hC : 0 ≤ C) (j : ℕ)
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (pay : ∀ v ∈ below T a b, ‖iteratedFDeriv ℝ (j+1) f v‖ ≤ C)
    (hx : x ∈ slab a b) {e : ContinuousMultilinearMap ℝ (fun _ : Fin j => X) E}
    (base : Tendsto (fun r => iteratedFDeriv ℝ j f (r,x)) (𝓝[>] 0) (𝓝 e)) :
    ‖terminal T (iteratedFDeriv ℝ j f) x - e‖ ≤ C*T x.1 := by
  have smooth (v) (hv : v ∈ below T a b) := jet_smooth (sm v hv) j
  have bound (v) (hv : v ∈ below T a b) : ‖fderiv ℝ (iteratedFDeriv ℝ j f) v‖ ≤ C := by
    rw [norm_fderiv_iteratedFDeriv]
    exact pay _ hv
  have top := (uniform hτ lo smooth bound).1.tendsto_at hx
  simp only [inset_eq] at top
  refine vertical_price (f := iteratedFDeriv ℝ j f) (hτ.trans (lo x.1)) C hC ?_ base
    (shift_limit top)
  intro r hr
  have mem : (r,x) ∈ below T a b := ⟨hr.1,hr.2,hx⟩
  exact ⟨(smooth _ mem).differentiableAt (by simp),bound _ mem⟩

end Roof

variable {ε t₀ κ c k A : ℝ} {P : Problem 2 State} {u : Development P}
    {q₀ : Chart} {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

theorem Lifted.entry_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : X → E} {f g : Point → E} {x : Base} {y : Icc a b} {t : ℝ} (ht : 0 < t)
    (lab : y.val 0 = x.2) (phase : ∀ v, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset x.1 y v)
    (per : ∀ j : PressureRows.Axis, Function.Periodic f ((2*Real.pi) • PressureRows.dy j))
    (inside : ContDiffAt ℝ ∞ g (atLabel t₀ y))
    (entry : f =ᶠ[𝓝 (atLabel t₀ y)] g)
    (source : ∀ s ∈ Ioo 0 t, m =ᶠ[𝓝 (s,x)] Lifted.lift t₀ f) (j : ℕ) :
    Tendsto (fun s => iteratedFDeriv ℝ j m (s,x)) (𝓝[>] 0)
      (𝓝 (iteratedFDeriv ℝ j (Lifted.lift t₀ g) (0,Lifted.side y.val,y.val 0))) := by
  let p := ((0,Lifted.side y.val,y.val 0) : X)
  have atP : Lifted.point t₀ p = atLabel t₀ y := by
    unfold p
    rw [Lifted.direct,add_zero]
  have srcEq : f =ᶠ[𝓝 (Lifted.point t₀ p)] g := by rw [atP]; exact entry
  have germ : Lifted.lift t₀ f =ᶠ[𝓝 p] Lifted.lift t₀ g :=
    srcEq.comp_tendsto (Lifted.point_smooth t₀).continuous.continuousAt.tendsto
  have atEntry : ContDiffAt ℝ ∞ g (Lifted.point t₀ p) := by rw [atP]; exact inside
  have sm : ContDiffAt ℝ ∞ (Lifted.lift t₀ f) p :=
    (atEntry.comp p (Lifted.point_smooth t₀).contDiffAt).congr_of_eventuallyEq germ
  obtain ⟨base,move⟩ := Lifted.move_back (f := f) (v := (0,x)) (t₀ := t₀)
    per lab phase sm
  have e := (germ.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) germ.self_of_nhds j
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at e
  have result : iteratedFDeriv ℝ j (Lifted.lift t₀ f) (0,x) =
      iteratedFDeriv ℝ j (Lifted.lift t₀ g) p := (move j).trans e
  have path : Tendsto (fun s : ℝ => (s,x)) (𝓝[>] 0) (𝓝 (0,x)) :=
    (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left
      nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have at0 := (Roof.jet_smooth base j).continuousAt.tendsto.comp path
  rw [result] at at0
  refine at0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  have same := source s hs
  have eq := (same.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) same.self_of_nhds j
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at eq
  exact eq.symm

theorem CenteredPencil.jet_entry (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (g : Continuous T) (src : Source u q₀ t₀ ε c k A a b) (j : ℕ)
    {x : Base} (hx : x ∈ slab (a 0) (b 0)) {y : Icc a b}
    (lab : y.val 0 = x.2) (phase : ∀ v, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset x.1 y v) :
    Tendsto (fun s => iteratedFDeriv ℝ j h.spacing (s,x)) (𝓝[>] 0)
      (𝓝 (iteratedFDeriv ℝ j (liftedSpacing q₀ t₀) (0,Lifted.side y.val,y.val 0))) := by
  let d := h.trial x.1
  exact Lifted.entry_jet (h.duration x.1).1 lab phase
    (fun v => spacing_periodic d.q (h.periodic x.1 v))
    (step_smooth (src.smooth y).graph normalIndex) (d.source_germ y (src.smooth y) (src.field y))
    (fun s hs => h.spacing_germ lo up g (show (s,x) ∈ below T (a 0) (b 0) from
      ⟨hs.1,hs.2,hx⟩)) j

theorem Budget.spacing_drift (w : Budget) (i : Family) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State}
      {u : Development P} {q₀ : Chart} {a b : Strip.Point 2}
      {t₀ κ r c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      ∀ x ∈ slab (a 0) (b 0), ∀ y : Icc a b, y.val 0 = x.2 →
      (∀ v, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset x.1 y v) →
      ∀ j : ℕ, j ≤ 11 →
      ‖terminal T (iteratedFDeriv ℝ j h.spacing) x -
        iteratedFDeriv ℝ j (liftedSpacing q₀ t₀) (0,Lifted.side y.val,y.val 0)‖ ≤ C*ε^50 := by
  obtain ⟨B,hB,price⟩ := w.common_bounds i
  refine ⟨B*2,by positivity,?_⟩
  filter_upwards [price,w.time_c1 i] with ε cost time
  intro P u q₀ a b t₀ κ r c k A T Y h hr left right lo up src x hx y lab phase j hj
  have entry := h.jet_entry lo up (time h lo up).1.continuous src j hx lab phase
  have pay := cost h hr left right lo up
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  refine (Roof.from_entry hτ h.floor hB j (fun v hv => (pay v hv).1)
    (fun v hv => (pay v hv).2 _ (Nat.succ_le_succ hj)) hx entry).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.duration x.1).2 hB

#print axioms Lifted.entry_jet
#print axioms Roof.from_entry
#print axioms CenteredPencil.jet_entry
#print axioms Budget.spacing_drift
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
