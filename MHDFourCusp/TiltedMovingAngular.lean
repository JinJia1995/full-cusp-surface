import MHDFourCusp.TiltedMovingExtra

/-!
# Quantitative contact graphs on one actual physical pressure cell

The only high-order smallness used at entry is the position comparison
already available from the measured Cauchy face. Derivatives after the
entry are all obtained from the actual common pencil and its dynamics.
-/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open PressureRows (Chart Axis dy)
open CartesianEnergy (perturbedProblem)
open Roof (Base below slab terminal follow)
open Lifted (readTilt)
open Collar (fixedEigen)
open scoped ContDiff

variable {ε t₀ κ c k A : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

theorem CenteredPencil.end_tilt {B : ℝ}
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (sm : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field x)
    (pay : ∀ x ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 12 →
      ‖iteratedFDeriv ℝ j h.field x‖ ≤ B)
    (z : Angles) :
    follow T h.label h.slant z = readTilt (follow T h.label h.field z) := by
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have first (x) (hx : x ∈ below T (a 0) (b 0)) := pay x hx (0+1) (by decide)
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at first
  have mem : (z,h.label z) ∈ slab (a 0) (b 0) := h.label_inside z
  have edge := (Roof.uniform hτ h.floor sm first).1.tendsto_at mem
  exact (readTilt.continuous.continuousAt.tendsto.comp edge).limUnder_eq

theorem Budget.end_arguments (w : Budget) (i : Family) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → Source u q₀ t₀ ε c k A a b →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z, let F := follow T h.label h.field z
           F.2.1.1 = 0 ∧ dist (pressureArgs F) (MHD.rest,0) ≤ ε^5+M*ε := by
  filter_upwards [w.final_range i] with ε range
  intro ξ u q₀ a b t₀ κ c k A T Y h started src entry z F
  let d := h.trial z
  let y := h.center z
  obtain ⟨X,Z,R,D,tr⟩ := (h.sheet z).dynamics.cusp
  rw [h.chart,h.map,h.time] at tr
  obtain ⟨_,eq,_⟩ := h.terminal_matches started z (h.phase z) tr
  have read : F = Z y := eq
  refine ⟨?_,?_⟩
  · rw [read,tr.spacing]
    exact h.zero z
  · have drift := (range d y (Z y) (tr.packed.tendsto_at y)).1
    apply (dist_triangle _ (q₀.args (atLabel t₀ y)) _).trans
    refine add_le_add ?_ (entry y)
    rw [read,← d.source_args y (src.smooth y) (src.field y)]
    exact (pressureArgs_dist _ (state d.q (d.F (atLabel 0 y)))).trans
      (by rwa [dist_eq_norm])

/-- Positive angular orders of the time, moving label and physical
longitude are controlled simultaneously. No new hypotheses on the
evolved charts or any of their derivatives enter the bound. -/
theorem Budget.angular_all (w : Budget) (i : Family) (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (π : Point →L[ℝ] F),
      (∀ j : Axis, π (dy j) = 0) → ∀ (f : F → ℝ),
      (∀ y : Icc a b, ∃ p, ∀ α : Word, α.length ≤ 12 →
         ‖jet α q₀.Φ (atLabel t₀ y) - jet α (f ∘ π) p‖ ≤ ε^110) →
      ContDiff ℝ 11 T ∧ ContDiff ℝ 10 h.label ∧
      ContDiff ℝ 11 (fun z => PressureRows.label (Y z)) ∧
      (∀ z, ‖iteratedFDeriv ℝ 11 T z‖ ≤ ε^16 ∧
        ‖iteratedFDeriv ℝ 11 (fun z => PressureRows.label (Y z)) z‖ ≤ ε^16) ∧
      ∀ z : Angles, ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
        ‖iteratedFDeriv ℝ j T z‖ ≤ ε^16 ∧
        ‖iteratedFDeriv ℝ j h.label z‖ ≤ ε^16 ∧
        ‖iteratedFDeriv ℝ j (fun z => PressureRows.label (Y z)) z‖ ≤ ε^16 := by
  obtain ⟨G,hG,full⟩ := w.field_bounds i
  obtain ⟨L,hL,common⟩ := w.common_bounds i
  obtain ⟨C,hC,slant₀⟩ := w.slant_bound i
  let B := 1+fastFactor i+G+L+C+‖readTilt‖*G
  have nonneg := mul_nonneg (norm_nonneg readTilt) hG
  have fast := fastFactor_pos i
  have big : 1 ≤ B := by unfold B; linarith only [fast,hG,hL,hC,nonneg]
  have hF : G ≤ B := by unfold B; linarith only [fast,hL,hC,nonneg]
  have hJ : L ≤ B := by unfold B; linarith only [fast,hG,hC,nonneg]
  have hK : ‖readTilt‖*G ≤ B := by unfold B; linarith only [fast,hG,hL,hC]
  have hS : C ≤ B := by unfold B; linarith only [fast,hG,hL,nonneg]
  have hR : fastFactor i ≤ B := by unfold B; linarith only [hG,hL,hC,nonneg]
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,full,common,slant₀,w.profile_jet i hk,
    w.end_arguments i M,w.late_bend i hk,Roof.extra_order i hk B M big]
    with ε he fields gaps costs regular terminalArg late solve
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row entry
    F _ _ π hπ f compare
  obtain ⟨label,time,_,_,_,place,der⟩ := regular h started hr left right lo up src
  refine ⟨time,label,?_⟩
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have gap := gaps h hr left right lo up
  have field := fields h started hr left right lo up
  have fee := costs h started hr left right lo up src π hπ f compare
  have sf (x) (hx : x ∈ below T (a 0) (b 0)) := (field x hx).1
  have sj (x) (hx : x ∈ below T (a 0) (b 0)) := (gap x hx).1
  have sk (x) (hx : x ∈ below T (a 0) (b 0)) : ContDiffAt ℝ ∞ h.slant x :=
    readTilt.contDiff.contDiffAt.comp (f := h.field) _ (sf x hx)
  have payF (x) (hx : x ∈ below T (a 0) (b 0)) (j : ℕ) (hj : j ≤ 12) :=
    ((field x hx).2 j hj).trans hF
  have payJ (x) (hx : x ∈ below T (a 0) (b 0)) (j : ℕ) (hj : j ≤ 12) :=
    ((gap x hx).2 j hj).trans hJ
  have payK (x) (hx : x ∈ below T (a 0) (b 0)) (j : ℕ) (hj : j ≤ 12) :
      ‖iteratedFDeriv ℝ j h.slant x‖ ≤ B := by
    refine (Roof.linear_price readTilt j ((sf x hx).of_le
      (WithTop.coe_le_coe.mpr (le_top (a := (j : ℕ∞)))))).trans ?_
    exact (mul_le_mul_of_nonneg_left ((field x hx).2 j hj) (norm_nonneg _)).trans hK
  have fine (x) (hx : x ∈ below T (a 0) (b 0)) (j : ℕ) (hj : j ≤ 11) :=
    (fee x hx j hj).trans (mul_le_mul_of_nonneg_right hS (pow_nonneg he.1.le 50))
  have second (x) (hx : x ∈ below T (a 0) (b 0)) := payJ x hx (0+1+1) (by decide)
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at second
  have third (x) (hx : x ∈ below T (a 0) (b 0)) := payJ x hx (0+1+1+1) (by decide)
  have args := terminalArg h started src entry
  refine solve (P := fun z => PressureRows.label (Y z)) hτ h.floor (time.of_le (by decide)) label h.label_inside sf sj sk
    payF payJ payK fine (h.trace_nonneg lo up) h.at_label ?_ ?_ (fun z => (args z).2)
      (h.contact_curl started lo up time.continuous sj sk
        (fun x hx j hj => payJ x hx j (hj.trans (by decide)))
        (fun x hx j hj => payK x hx j (hj.trans (by decide)))) ?_ (place.differentiable (by decide))
  · intro z
    have curve := late (h.trial z) (fun y => by
      rw [(h.trial z).source_bend y (src.smooth y) (src.field y)]
      exact src.curve y)
    exact h.trace_bend hr left right lo up (time.of_le (by decide))
      sj second third z (h.label z) (h.label_inside z) curve
  · intro z
    have bound := h.trace_rate sj second z (h.label_inside z) (h.phase z)
    exact ⟨bound.1,bound.2.trans (mul_le_mul_of_nonneg_right hR he.1.le)⟩
  · intro z e
    have law := h.position_contact_deriv started (time.differentiable (by decide))
      (label.differentiable (by decide)) z (der _ (h.label_inside z)) (args z).1 e
    rw [row] at law
    rw [h.end_tilt sf payF z,Roof.rowAt_eval,← add_assoc]
    exact law

theorem Budget.angular_small (w : Budget) (i : Family) (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (π : Point →L[ℝ] F),
      (∀ j : Axis, π (dy j) = 0) → ∀ (f : F → ℝ),
      (∀ y : Icc a b, ∃ p, ∀ α : Word, α.length ≤ 12 →
         ‖jet α q₀.Φ (atLabel t₀ y) - jet α (f ∘ π) p‖ ≤ ε^110) →
      ContDiff ℝ 11 T ∧ ContDiff ℝ 10 h.label ∧
      ContDiff ℝ 10 (fun z => PressureRows.label (Y z)) ∧
      ∀ z : Angles, ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
        ‖iteratedFDeriv ℝ j T z‖ ≤ ε^16 ∧
        ‖iteratedFDeriv ℝ j h.label z‖ ≤ ε^16 ∧
        ‖iteratedFDeriv ℝ j (fun z => PressureRows.label (Y z)) z‖ ≤ ε^16 := by
  filter_upwards [w.angular_all i hk M] with ε solve
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row entry
    F _ _ π hπ f compare
  obtain ⟨time,label,place,_,bounds⟩ :=
    solve h started hr left right lo up src row entry π hπ f compare
  exact ⟨time,label,place.of_le (by decide),bounds⟩

#print axioms Budget.angular_all
#print axioms CenteredPencil.end_tilt
#print axioms Budget.end_arguments
#print axioms Budget.angular_small
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
