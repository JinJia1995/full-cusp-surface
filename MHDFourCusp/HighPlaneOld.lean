import MHDFourCusp.HighPlaneCalculus

/-!
# All fixed orders in the original ray coordinates

We apply the regional estimates with the requested order instead of
the order six used in continuation. At a point strictly before contact,
the smooth extensions agree with the original fields on a neighborhood.
This converts each ordered derivative into a single mixed partial.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Chain Filter Set Topology
open MHD MHD.PlaneEquations MHD.Pressure Regional
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => Sample.incoming i ρ L B

/-- The reference point before replacing the original label by pressure. -/
def original (c : Σ₀) := c.w.H c.v

theorem original_box (c : Σ₀) : original c ∈ past c.start (c.τ i) (c.a i) :=
  c.w.earlier c.box c.interior_time.2

theorem original_open (c : Σ₀) : past c.start (c.τ i) (c.a i) ∈ 𝓝 (original c) :=
  (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (original_box c)

theorem inside_closed {l t b : ℝ} {z : Point} (hz : z ∈ past l t b) :
    closed l t b ∈ 𝓝 z :=
  prod_mem_nhds (Ioc_mem_nhds hz.1.1 hz.1.2) (isOpen_Ioo.mem_nhds hz.2)

theorem old_bounds (n : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ c : Σ₀ in 𝓕,
      Mixed.Bounds i c.U (PlaneRays.X c.U i) (original c) n 3 C c.ε := by
  obtain ⟨K,_,_,_,C,hC,h⟩ := Regional.estimates (p := 3) (A := 18)
    (τ := 73) (δ := 1/2) n (by decide) horizon_pos.le (by norm_num)
    le_rfl (by norm_num [MHDFourCusp.Entry.radius]) (by norm_num)
  refine ⟨C,hC,?_⟩
  have ht : Tendsto Sample.ε 𝓕 (𝓝[>] (0:ℝ)) := tendsto_comap
  filter_upwards [ht.eventually h] with c hc
  have hr := c.h.ready
  have e := hc _ _ hr.formation.regular (fun y => (hr.tops.horizon_bound y).le)
  have hp := original_box c
  have k := hr.attained_in (half_sub hp)
  have he := (e.late _ k.below ((hr.formation.late i).trans hp.1.1.le)).strip i
  unfold Bootstrap.q at he
  rw [k.inverse] at he
  exact he (hr.in_principal (half_sub hp).2)

theorem word_as_part {f : Scalar} {z : Point} (h : Mixed.Local f z) (α : List Bool) :
    mixed axis α f z = Mixed.part (α.count true) (α.count false) f z := by
  induction α generalizing f with
  | nil => rfl
  | cons j α ih =>
    rw [mixed_cons]
    cases j with
    | false =>
      simp [List.count_cons]
      rw [Mixed.part_succ h]
      exact ih (h.deriv _)
    | true =>
      simp [List.count_cons]
      rw [Mixed.part,Mixed.label_succ]
      exact ih (h.deriv _)

private theorem count_axes (α : List Bool) : α.count true + α.count false = α.length := by
  induction α with
  | nil => simp
  | cons j α ih => cases j <;> simp [List.count_cons] <;> omega

theorem word_scale {f : Scalar} {z : Point} (h : Mixed.Local f z) (α : List Bool) (a : ℝ) :
    mixed axis α (fun y => a * f y) z = a * mixed axis α f z := by
  induction α generalizing f with
  | nil => rfl
  | cons j α ih =>
    have he : directional axis j (fun y => a * f y) =ᶠ[𝓝 z]
        fun y => a * directional axis j f y := by
      unfold Mixed.Local at h
      filter_upwards [h] with y hy
      exact DFunLike.congr_fun
        (((hy.differentiableAt (by simp)).hasFDerivAt.const_smul a).fderiv) (axis j)
    rw [mixed_cons,mixed_cons,(Germ.mixed_eventuallyEq axis α he).self_of_nhds]
    exact ih (h.deriv _)

/-- The weight is allowed to contain a negative power of ε when the
corresponding row carries a compensating power. -/
theorem old_scaled (n : ℕ) (r : Mixed.Row) {f : Σ₀ → Scalar} {w : Σ₀ → ℝ} {D : ℝ}
    (hr : ∀ c, ContDiffOn ℝ ∞ (f c) (closed c.start (c.τ i) (c.a i)))
    (he : ∀ c, EqOn (f c) (Mixed.Row.obs i c.U (PlaneRays.X c.U i) r)
      (past c.start (c.τ i) (c.a i)))
    (hw : ∀ c, |w c| * Mixed.Row.scale 3 c.ε r ≤ D) :
    PlaneJets 𝓕 original n (fun c z => w c * f c z) := by
  have hloc (c : Σ₀) : Mixed.Local (f c) (original c) :=
    eventually_of_mem (original_open c) fun _ hz => (hr c).contDiffAt (inside_closed hz)
  refine ⟨fun c => contDiffAt_const.mul (hloc c).here,?_⟩
  obtain ⟨C,hC,h⟩ := old_bounds (i := i) (ρ := ρ) (L := L) (B := B) n
  intro α ha
  apply Uniform.of_le (C := C * D)
  filter_upwards [h] with c hc
  have hg : f c =ᶠ[𝓝 (original c)] Mixed.Row.obs i c.U (PlaneRays.X c.U i) r :=
    eventually_of_mem (original_open c) fun _ hz => he c hz
  have hb := hc r (α.count true) (α.count false)
    (by rw [count_axes]; exact ha)
  rw [word_scale (hloc c),word_as_part (hloc c),Mixed.part,
    Commuted.T_congr _ (Mixed.label_congr _ hg),Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hw c) hC.le

theorem old_plain (n : ℕ) (r : Mixed.Row) {f : Σ₀ → Scalar}
    (hr : ∀ c, ContDiffOn ℝ ∞ (f c) (closed c.start (c.τ i) (c.a i)))
    (he : ∀ c, EqOn (f c) (Mixed.Row.obs i c.U (PlaneRays.X c.U i) r)
      (past c.start (c.τ i) (c.a i))) :
    PlaneJets 𝓕 original n f := by
  have hw (c : Σ₀) : |(1:ℝ)| * Mixed.Row.scale 3 c.ε r ≤ 1 := by
    rw [abs_one,one_mul]
    cases r <;> simp only [Mixed.Row.scale] <;>
      first | exact c.small | exact le_rfl | exact pow_le_one₀ c.pos.le c.small
  simpa only [one_mul] using old_scaled n r hr he hw

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
