import MHDFourCusp.TiltedMovingBulk
import MHDFourCusp.TiltedMovingMeasuredProfile
import MHDFourCusp.TiltedMovingHigh

/-!
# The last face of the physical pressure chart

The incoming map is jointly regular up to the last face. The
quadratic lower estimate shows there is exactly one zero per
angle, on the same chart and the same development as the physical
gradient and signed cube-root formulas.
-/
set_option autoImplicit false
set_option maxHeartbeats 7100000
set_option maxRecDepth 10600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open FullAtlas (event)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)
open Roof (Base terminal graph below slab past incoming)
open scoped ContDiff

theorem pressure_coordinate (i : Family) {ε l C : ℝ} (he : 0 < ε) {F : State}
    (gauge : ((fixedEigen i).scaled ε).ℓ F = l+C) :
    F p = (ε * Pressure.slope i) * (l+C) := by
  rw [PressureRows.Eigen.scaled] at gauge
  have row : (fixedEigen i).ℓ = Pressure.row (Pressure.slope i) :=
    (Terminal.fixedSelection i).branch.signed
  simp only [row] at gauge
  change ε⁻¹ * ((Pressure.slope i)⁻¹ * F p) = l+C at gauge
  rw [← gauge]
  field_simp [Pressure.slope_ne i,he.ne']

theorem Budget.final_spacing (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      Source u q₀ t₀ ε c k A a b →
      ∀ z : Angles, ∀ l ∈ Icc (a 0) (b 0),
      let J := (terminal T h.field (z,l)).2.1.1
      tubeLow i k * (l - h.label z)^2 ≤ J ∧ J ≤ tubeHigh i w * (l - h.label z)^2 ∧
      (J = 0 ↔ l = h.label z) := by
  filter_upwards [w.normal_slices i hk] with ε slices
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right src z l hl J
  let d := h.trial z
  let y : Icc a b := ⟨_,normalLabel_mem (h.center z) hl⟩
  have phase (j : Fin 2) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j :=
    h.phase z j
  obtain ⟨W,Z,R,D,tr⟩ := (h.sheet z).dynamics.cusp
  have key := h.trial_trace z tr
  have read : terminal T h.field (z,l) = Z y :=
    (h.terminal_matches started z phase key).2.1
  have eq : J = (h.sheet z).G y := by
    unfold J
    rw [read]
    exact key.spacing y
  have lim : Tendsto (fun s => normalSpacing d.q d.F (h.center z) s l) (𝓝[<] d.T) (𝓝 J) := by
    rw [eq]
    exact (h.trial_last z).limit.tendsto_at y
  have live := (slices d hr left right src (h.trial_last z) (h.center z) (h.zero z)).1
  have mem : l ∈ Tube.Labels r := by unfold Tube.Labels; rwa [← left,← right]
  have fac (C : ℝ) :
      Tendsto (fun s => C*(ε*(d.T-s)+(l-h.label z)^2)) (𝓝[<] d.T)
        (𝓝 (C*(l-h.label z)^2)) := by
    have cont : Continuous (fun s => C*(ε*(d.T-s)+(l-h.label z)^2)) := by fun_prop
    simpa only [sub_self,mul_zero,zero_add] using
      (cont.tendsto d.T).mono_left (nhdsWithin_le_nhds (s := Iio d.T))
  have lower : tubeLow i k * (l - h.label z)^2 ≤ J :=
    le_of_tendsto_of_tendsto (fac _) lim
      (Filter.Eventually.mono (Ico_mem_nhdsLT d.pos : ∀ᶠ s in 𝓝[<] d.T, s ∈ Ico 0 d.T)
        fun s hs => ((live s hs).bounds _ mem).1)
  have upper : J ≤ tubeHigh i w * (l - h.label z)^2 :=
    le_of_tendsto_of_tendsto lim (fac _)
      (Filter.Eventually.mono (Ico_mem_nhdsLT d.pos : ∀ᶠ s in 𝓝[<] d.T, s ∈ Ico 0 d.T)
        fun s hs => ((live s hs).bounds _ mem).2)
  refine ⟨lower,upper,⟨?_,?_⟩⟩
  · intro zero
    apply Classical.byContradiction
    intro hne
    have positive := mul_pos (tubeLow_pos i hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    exact (not_lt_of_ge (lower.trans_eq zero)) positive
  · intro same
    rw [same,sub_self,sq,zero_mul,mul_zero] at lower upper
    exact le_antisymm upper lower

#print axioms pressure_coordinate
#print axioms Budget.final_spacing
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
