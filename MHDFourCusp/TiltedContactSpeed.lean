import MHDFourCusp.TiltedContactProfile
import MHDFourCusp.TiltedCollarEntrance
import MHDFourCusp.TiltedCollarNeighborhood

/-!
# The physical velocity on a supporting pressure line

The initial residual is in normalized units. The first time word
controls its drift in physical units on the whole half-open interval.
Multiplication by the pressure row costs one inverse power of ε. The
estimate is uniform before choosing a trial or a development.
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart D db)
open Divergence (dt)
open Collar (Spectrum fixedEigen common_spectrum entranceCost)
open MaterialShrink (normalUnits)
open scoped ContDiff

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {a b : Strip.Point 2} {i : Family} {t₀ ε s : ℝ} {w : Budget} {g : Icc a b → ℝ}

theorem Trial.packed_move (d : Trial u q₀ t₀ i ε g w) (hs : s ∈ Ico 0 d.T)
    (y : Icc a b) (rate : ∀ v ∈ Ico 0 d.T,
      ‖jet [none] (state d.q ∘ d.F) (atLabel v y)‖ ≤ w.B₀+2) :
    ‖state d.q (d.F (atLabel s y)) - state d.q (d.F (atLabel 0 y))‖ ≤ (w.B₀+2)*s := by
  let f := fun v => (state d.q ∘ d.F) (atLabel v y)
  have sub : Icc 0 s ⊆ Ico 0 d.T := fun _ hv => ⟨hv.1,hv.2.trans_lt hs.2⟩
  have direction (v : ℝ) (hv : v ∈ Icc 0 s) :
      HasDerivAt f (jet [none] (state d.q ∘ d.F) (atLabel v y)) v := by
    have hd : HasDerivAt (fun r => atLabel r y) dt v := by
      simpa only [one_smul] using ((hasDerivAt_id' v).smul_const dt).add_const (Cartesian.spatial 2 y)
    have comp := ((d.data v (sub hv) y).2.2.2.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v hd
    exact comp
  have bound (v : ℝ) (hv : v ∈ Icc 0 s) : ‖deriv f v‖ ≤ w.B₀+2 := by
    rw [(direction v hv).deriv]
    exact rate v (sub hv)
  have drift := (convex_Icc (𝕜 := ℝ) (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (direction v hv).differentiableAt) bound
    (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at drift
  exact drift

private theorem Trial.entry_residual (d : Trial u q₀ t₀ i ε g w) (he : 0 < ε) (y : Icc a b) :
    ‖(state d.q (d.F (atLabel 0 y))).2.2‖ ≤ w.B₀*ε := by
  let z := state d.q (d.F (atLabel 0 y))
  let v := normalUnits ε z
  have init : ‖v‖ ≤ w.B₀ := d.jets y [] (by simp)
  have cost : ‖ε⁻¹ • z.2.2‖ ≤ w.B₀ :=
    (norm_snd_le v.2).trans ((norm_snd_le v).trans init)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_eq_div] at cost
  exact (div_le_iff₀ he).mp cost

/-- This bound is for D_t Φ itself, before passing to the contact where
the correction J σ vanishes. -/
theorem Budget.line_speed (w : Budget) (i : Family) (M : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
        {a b : Strip.Point 2} {t₀ c k A : ℝ} {g : Icc a b → ℝ}
        (d : Trial u q₀ t₀ i ε g w) {m : ℝ → ℝ} {G : Icc a b → ℝ},
        Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
        (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
        LastSpacing i ε 0 d.T (fun t (y : Icc a b) => d.q.J (d.F (atLabel t y))) m G →
        ∀ y, G y = 0 → ∀ s ∈ Ico 0 d.T, |D dt d.q.Φ (d.F (atLabel s y))| ≤ C := by
  obtain ⟨κ,H,spec⟩ := common_spectrum
  have hB := w.hB
  have hH := spec.cost
  have tiny : ∀ᶠ ε in 𝓝 (0:ℝ), (w.B₀+2)*(51/49)*ε^49 < 1 :=
    (show ContinuousAt (fun e : ℝ => (w.B₀+2)*(51/49)*e^49) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), ε+M*ε < κ/2 :=
    (show ContinuousAt (fun e : ℝ => e+M*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos spec.pos)
  have floor : ∀ᶠ ε in 𝓝 (0:ℝ), fastFactor i*(51/49)*ε^51 < 1 :=
    (show ContinuousAt (fun e : ℝ => fastFactor i*(51/49)*e^51) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  refine ⟨entranceCost H (w.B₀+1),by unfold entranceCost; positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,tiny.filter_mono nhdsWithin_le_nhds,
    small.filter_mono nhdsWithin_le_nhds,floor.filter_mono nhdsWithin_le_nhds,
    w.packed_bound i] with ε he short ball stop bound
  intro P u q₀ a b t₀ c k A g d m G src row init last y zero s hs
  have dt' : d.T ≤ (51/49)*ε^50 := by simpa using last.duration
  have b : (w.B₀+2)*s ≤ ε := by
    have aux := mul_le_mul_of_nonneg_left (hs.2.le.trans dt') (show 0 ≤ w.B₀+2 by positivity)
    linarith only [aux,mul_lt_mul_of_pos_right short he.1]
  let p := d.F (atLabel s y)
  let p₀ := d.F (atLabel 0 y)
  have move : ‖state d.q p - state d.q p₀‖ ≤ ε :=
    (d.packed_move hs y (fun v hv => bound d v hv y [none] (by simp))).trans b
  have room : dist (d.q.args p) (MHD.rest,0) ≤ κ/2 := by
    apply (dist_triangle _ (d.q.args p₀) _).trans
    have incoming : d.q.args p₀ = q₀.args (atLabel t₀ y) :=
      d.source_args y (src.smooth y) (src.field y)
    have start : dist (d.q.args p₀) (MHD.rest,0) ≤ M*ε := by rw [incoming]; exact init y
    exact (add_le_add ((Collar.args_by_state d.q p p₀).trans move) start).trans ball.le
  have cap : d.q.J p ≤ 1 := by
    have bound' := (last.cone s hs y).2
    rw [zero,sub_zero] at bound'
    refine bound'.trans ?_
    have ht := mul_le_mul_of_nonneg_left
      ((sub_le_self d.T hs.1).trans dt') (mul_pos (fastFactor_pos i) he.1).le
    linarith only [ht,stop]
  have residual : ‖(state d.q p).2.2‖ ≤ (w.B₀+1)*ε := by
    let δ := state d.q p - state d.q p₀
    have change' : ‖(state d.q p).2.2 - (state d.q p₀).2.2‖ ≤ ε :=
      (norm_snd_le δ.2).trans ((norm_snd_le δ).trans move)
    have init' : ‖(state d.q p₀).2.2‖ ≤ w.B₀*ε := d.entry_residual he.1 y
    linarith only [(norm_sub_norm_le _ _).trans change',init']
  have valid := (d.data s hs y).1.valid
  have eq := d.row.trans row
  have mem := spec.contains (Metric.mem_closedBall.mpr (room.trans (half_le_self spec.pos.le)))
  exact spec.first_of_shift eq valid cap room (spec.shift_of_residual he.1 eq valid cap mem residual) none

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.line_speed
