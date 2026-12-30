import MHDFourCusp.TiltedContactSpeed

/-! The selected contact and its entrance position use exactly the same
pressure label. No choice of minimizing label as a function of time
enters this comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Chart D label)
open Divergence (dt)
open Collar (fixedEigen)

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {a b : Strip.Point 2} {i : Family} {t₀ ε κ C : ℝ} {w : Budget}
  {T : Angles → ℝ} {Y : Angles → Point} {g : Icc a b → ℝ}

theorem Trial.unit_move (d : Trial u q₀ t₀ i ε g w) {y : Icc a b} (unit : g y = 1)
    (speed : ∀ s ∈ Ico 0 d.T, |D dt d.q.Φ (d.F (atLabel s y))| ≤ C)
    {s : ℝ} (hs : s ∈ Ico 0 d.T) :
    |d.q.Φ (d.F (atLabel s y)) - q₀.Φ (atLabel t₀ y)| ≤ C*s := by
  let f := fun v => d.q.Φ (atLabel (t₀+v) y)
  have stamp (v : ℝ) : d.F (atLabel v y) = atLabel (t₀+v) y := by
    rw [d.clock,unit,mul_one]
  have direction (v : ℝ) (hv : v ∈ Icc 0 s) :
      HasDerivAt f (D dt d.q.Φ (atLabel (t₀+v) y)) v := by
    have sm := (d.data v ⟨hv.1,hv.2.trans_lt hs.2⟩ y).1
    rw [stamp] at sm
    have hd : HasDerivAt (fun r => atLabel (t₀+r) y) dt v := by
      simpa only [one_smul] using
        (((hasDerivAt_id' v).const_add t₀).smul_const dt).add_const (Cartesian.spatial 2 y)
    have comp := (sm.graph.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hd
    exact comp
  have bound (v : ℝ) (hv : v ∈ Icc 0 s) : ‖deriv f v‖ ≤ C := by
    rw [(direction v hv).deriv,Real.norm_eq_abs,← stamp]
    exact speed v ⟨hv.1,hv.2.trans_lt hs.2⟩
  have drift := (convex_Icc (𝕜 := ℝ) (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (direction v hv).differentiableAt) bound
    (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  rw [stamp]
  simpa only [f,add_zero,d.initial y,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] using drift

theorem CenteredPencil.position_limit (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (z : Angles) : let d := h.trial z
    Tendsto (fun s => d.q.Φ (d.F (atLabel s (h.center z)))) (𝓝[<] d.T) (𝓝 (label (Y z))) := by
  obtain ⟨X,Z,R,A,tr⟩ := (h.sheet z).dynamics.cusp
  rw [h.limit_label z tr]
  exact (h.trial_trace z tr).position.tendsto_at (h.center z)

/-- One threshold works for all the supports and all members of the
perturbation ball. The two estimates compare actual pressure labels
and actual physical positions respectively. -/
theorem Budget.anchor_motion (w : Budget) (i : Family) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z, |(h.center z).val 0| ≤ ε^25 ∧
        |label (Y z) - q₀.Φ (atLabel t₀ (h.center z))| ≤ ε^49 := by
  obtain ⟨C,hC,rate⟩ := w.line_speed i M
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), fastFactor i*(51/49)*ε < w.d :=
    (show ContinuousAt (fun e : ℝ => fastFactor i*(51/49)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using w.hd)
  have short : ∀ᶠ ε in 𝓝 (0:ℝ), C*(51/49)*ε < 1 :=
    (show ContinuousAt (fun e : ℝ => C*(51/49)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [rate,Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds,
    short.filter_mono nhdsWithin_le_nhds] with ε speed he fee cost
  intro P u q₀ a b t₀ κ c k A T Y h src row init z
  let d := h.trial z
  let y := h.center z
  have last := h.trial_last z
  have he₀ := he.1
  constructor
  · have floor := last.zero_label d.pos he.1 (h.zero z) (d.floor y)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply le_of_mul_le_mul_left _ w.hd
    refine floor.trans ?_
    linarith only [mul_lt_mul_of_pos_right fee (pow_pos he.1 50)]
  have v := speed d src row init last y (h.zero z)
  have unit : History.speed κ (h.p z) (offset z y) = 1 :=
    center_speed (h.phase z) y (fun _ => rfl)
  have ht : d.T ≤ (51/49)*ε^50 := by simpa only [sub_zero] using last.duration
  apply le_of_tendsto ((h.position_limit z).sub_const _).abs
  filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
  refine (d.unit_move unit v hs).trans ?_
  have time := mul_le_mul_of_nonneg_left (hs.2.le.trans ht) hC.le
  linarith only [time,mul_lt_mul_of_pos_right cost (pow_pos he.1 49)]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.anchor_motion
