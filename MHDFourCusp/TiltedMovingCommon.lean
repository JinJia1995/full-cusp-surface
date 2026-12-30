import MHDFourCusp.TiltedMovingContactTime
import MHDFourCusp.TiltedMovingRoof
import MHDFourCusp.TiltedChartLiftBounds

/-!
# One physical spacing on the union of the supporting charts

The chart index is chosen pointwise. Agreement of the two pressure
inverses on their common physical histories turns the field into the
germ of any fixed chart covering the point. No regularity of the
choice, or of the maximizing parameter, is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles Slope qCos rate)
open History (angleFrom liftAngle speed)
open PressureRows (Chart)
open Roof (Base below slab inset terminal)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart} {w : Budget}
  {a b : Strip.Point 2} {t₀ ε κ r : ℝ} {i : Family} {T : Angles → ℝ} {X : Angles → Point}

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T X)

/-- This is elapsed physical time, with the carrier label held fixed. -/
def spacing (v : FullSine.X) := liftedSpacing (h.trial v.2.1).q t₀ v

include h in
theorem floor (z : Angles) : T 0/4 < T z := by
  have price := mul_le_mul_of_nonneg_left
    (FullCover.torus_rate h.positive h.small (h.supports.size 0) (z-0)).1
    (h.duration 0).1.le
  have order := price.trans (h.supports.below 0 z)
  linarith only [(h.duration 0).1,order]

private theorem phase_trig {z : Angles} {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j) :
    (∀ j : Fin 2, 0 < Real.cos (y.val j.succ - z j)) ∧
    (fun j : Fin 2 => z j + Real.arcsin (Real.sin (y.val j.succ - z j))) = z := by
  have cos (j : Fin 2) : Real.cos (y.val j.succ-z j) = 1 := (Real.cos_eq_one_iff _).mpr (phase j)
  refine ⟨fun j => (cos j).symm ▸ zero_lt_one,?_⟩
  funext j
  have sin : Real.sin (y.val j.succ-z j) = 0 := by
    nlinarith only [Real.sin_sq_add_cos_sq (y.val j.succ-z j),cos j]
  rw [sin,Real.arcsin_zero,add_zero]

private theorem phase_lift {z : Angles} {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j) :
    liftAngle z (FullLeaves.Well.coords (angleFrom z y)) = z := by
  refine Eq.trans ?_ (phase_trig phase).2
  funext j
  fin_cases j <;> rfl

theorem readout (z : Angles) {θ : Angles} {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset θ y j) (s : ℝ) :
    liftedSpacing (h.trial z).q t₀ (s,θ,y.val 0) = (h.sheet z).q.J (atLabel (t₀+s) y) := by
  obtain ⟨cos,eq⟩ := phase_trig phase
  rw [h.chart z]
  have e := liftedSpacing_eq (h.trial z).q t₀ (h.periodic z) θ y.val cos s
  rwa [eq] at e

theorem read_center {θ : Angles} {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset θ y j) (s : ℝ) :
    h.spacing (s,θ,y.val 0) = (h.sheet θ).q.J ((h.sheet θ).F (atLabel s y)) := by
  rw [(h.sheet θ).clock,center_speed phase y (fun _ => rfl),mul_one]
  exact h.readout θ phase s

theorem spacing_eq (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (z : Angles) {v : FullSine.X}
    (hv : v ∈ below T (a 0) (b 0))
    (live : v.1 < T z*speed κ (h.p z) (v.2.1-z)) :
    h.spacing v = liftedSpacing (h.trial z).q t₀ v := by
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up (Ioo_subset_Icc_self hv.2.2) v.2.1
  have unit : speed κ (h.p v.2.1) (offset v.2.1 y) = 1 := center_speed phase y (fun _ => rfl)
  have first : 0 < speed κ (h.p v.2.1) (offset v.2.1 y) := unit.symm ▸ zero_lt_one
  have second : 0 < speed κ (h.p z) (offset z y) :=
    (by norm_num : (0:ℝ) < 1/2).trans_le
      (FullCover.torus_rate h.positive h.small (h.supports.size z) _).1
  have eq := chart_overlap (by rw [(h.sheet v.2.1).row,(h.sheet z).row])
    (((h.sheet v.2.1).initial y).trans ((h.sheet z).initial y).symm)
    first second ((h.sheet v.2.1).ray y) ((h.sheet z).ray y) hv.1.le
    (by rw [h.stop,unit,mul_one]; exact hv.2.1)
    (by rw [h.stop,h.rate z phase]; exact live)
  rw [← h.readout v.2.1 phase,← h.readout z phase,lab] at eq
  exact eq

theorem spacing_germ (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (g : Continuous T)
    {v : FullSine.X} (hv : v ∈ below T (a 0) (b 0)) :
    h.spacing =ᶠ[𝓝 v] liftedSpacing (h.trial v.2.1).q t₀ := by
  have op : IsOpen (below T (a 0) (b 0)) :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst (g.comp continuous_snd.fst)).inter
        ((Roof.open_slab _ _).preimage continuous_snd))
  have cont : Continuous (fun x : FullSine.X => T v.2.1*speed κ (h.p v.2.1) (x.2.1-v.2.1)) := by
    simp only [speed,FullCover.rate,qCos,FullCover.dot,FullCover.vSin_apply,Pi.sub_apply]
    fun_prop
  have live : v.1 < T v.2.1*speed κ (h.p v.2.1) (v.2.1-v.2.1) := by
    simpa [speed,FullCover.rate,qCos,FullCover.dot] using hv.2.1
  filter_upwards [op.mem_nhds hv,(isOpen_lt continuous_fst cont).mem_nhds live] with x hx hX
  exact h.spacing_eq lo up _ hx hX

theorem terminal_read {θ : Angles} {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset θ y j) :
    terminal T h.spacing (θ,y.val 0) = (h.sheet θ).G y := by
  have step : Tendsto (fun r : ℝ => T θ+r) (𝓝[<] 0) (𝓝[<] (h.sheet θ).T) := by
    rw [h.stop,tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa only [add_zero] using
        ((tendsto_const_nhds (x := T θ)).add (tendsto_id.mono_left
          (nhdsWithin_le_nhds (s := Iio 0) (a := (0:ℝ)))))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact add_lt_of_neg_right (T θ) (show r < 0 from hr)
  apply Tendsto.limUnder_eq
  refine (((h.sheet θ).last.limit.tendsto_at y).comp step).congr' ?_
  filter_upwards with r
  rw [Roof.inset_eq,h.read_center phase]
  rfl

end CenteredPencil

/-- The differentiated field uses the same common subcell and measured
histories. The constant is chosen before the amplitude and the charts. -/
theorem Budget.common_bounds (w : Budget) (i : Family) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
        {a b : Strip.Point 2} {t₀ κ r : ℝ} {T : Angles → ℝ} {X : Angles → Point}
        (h : CenteredPencil u q₀ t₀ i ε κ w a b T X),
        0 < r → a 0 = -r → b 0 = r →
        (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
        ∀ v ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.spacing v ∧
          ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j h.spacing v‖ ≤ C := by
  obtain ⟨C,hC,fee⟩ := w.lift_bounds_order i 12 le_rfl
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,w.time_c1 i,fee] with ε he reg bound
  intro P u q₀ a b t₀ κ r T X h hr left right lo up v hv
  have same := h.spacing_germ lo up (reg h lo up).1.continuous hv
  obtain ⟨y,lab,phase⟩ := angle_label_at lo up (Ioo_subset_Icc_self hv.2.2) v.2.1
  have unit : speed κ (h.p v.2.1) (angleFrom v.2.1 y) = 1 :=
    center_speed phase y (fun _ => rfl)
  have live : v.1 < (h.trial v.2.1).T * speed κ (h.p v.2.1) (angleFrom v.2.1 y) := by
    rw [← h.time,h.stop,unit,mul_one]
    exact hv.2.1
  have small : v.1 ≤ 4 := by
    linarith only [hv.2.1,(h.duration v.2.1).2,pow_le_one₀ he.1.le he.2.le (n := 50)]
  have cost := bound (h.trial v.2.1) (h.periodic v.2.1) h.positive h.small
    (h.supports.size v.2.1) hr left right lo up y (CenteredPencil.phase_trig phase).1
    v.1 hv.1.le small live
  dsimp only at cost
  rw [CenteredPencil.phase_lift phase,lab] at cost
  refine ⟨cost.1.congr_of_eventuallyEq same,?_⟩
  intro j hj
  have eq := (same.filter_mono (nhdsWithin_le_nhds (s := univ))).iteratedFDerivWithin_eq
    (𝕜 := ℝ) same.self_of_nhds j
  rw [iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at eq
  exact (congrArg norm eq).trans_le (cost.2 j hj)

#print axioms CenteredPencil.spacing_germ
#print axioms CenteredPencil.terminal_read
#print axioms Budget.common_bounds
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
