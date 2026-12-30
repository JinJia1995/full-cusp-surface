import MHDFourCusp.TiltedMovingBootstrap

/-!
# The first two contact laws require only a first-order sample

The transport laws for the time and physical location of the cusp
do not contain second derivatives of the slant. Consequently one
more angular derivative is available here than for the label.
-/
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et ea)
open PressureRows (Args)
open Collar (fixedEigen)
open scoped ContDiff

/-- Delete the second-order observations. This preserves both physical slopes. -/
def short (x : Values) : Values :=
  (x.1,x.2.1,(x.2.2.1.1,0,1),x.2.2.2.1,x.2.2.2.2.1,0)

theorem short_size {B : ℝ} (big : 1 ≤ B) {x : Values} (size : ‖x‖ ≤ B) :
    ‖short x‖ ≤ B := by
  simp only [short,Prod.norm_def,max_le_iff,norm_zero,norm_one] at size ⊢
  have hB := zero_le_one.trans big
  exact ⟨size.1,size.2.1,⟨size.2.2.1.1,hB,big⟩,size.2.2.2.1,size.2.2.2.2.1,hB⟩

theorem short_price (i : Family) (B M : ℝ) (big : 1 ≤ B) :
    ∃ H ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : Values, ‖x‖ ≤ B →
      dist (pressureArgs x.2.1) (MHD.rest,0) ≤ ε^5+M*ε →
      clockFactor i ≤ -x.2.2.1.1 →
      ContDiffAt ℝ ∞ timeSlope (short x) ∧ ContDiffAt ℝ ∞ (placeSlope i) (short x) ∧
      (∀ j : ℕ, j ≤ 10 → ‖iteratedFDeriv ℝ j timeSlope (short x)‖ ≤ H) ∧
      (∀ j : ℕ, j ≤ 10 → ‖iteratedFDeriv ℝ j (placeSlope i) (short x)‖ ≤ H) := by
  let restPoint : Args := (MHD.rest,0)
  have good : ∀ᶠ y : Args in 𝓝 restPoint, ContDiffAt ℝ ∞ (fixedEigen i).speed y :=
    (Terminal.fixedSelection i).branch.smooth.mono fun _ h => h.1
  obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp good
  let S := {x : Values | dist (pressureArgs x.2.1) restPoint ≤ δ/2 ∧
                clockFactor i ≤ -x.2.2.1.1 ∧ 1 ≤ x.2.2.1.2.2}
  have closed : IsClosed S := by
    have cont : Continuous (fun x : Values => dist (pressureArgs x.2.1) restPoint) := by
      unfold pressureArgs
      fun_prop
    have fall : Continuous (fun x : Values => -x.2.2.1.1) := by fun_prop
    have bend : Continuous (fun x : Values => x.2.2.1.2.2) := by fun_prop
    exact (isClosed_le cont continuous_const).inter
      ((isClosed_le continuous_const fall).inter (isClosed_le continuous_const bend))
  let R := Metric.closedBall 0 B ∩ S
  have compact : IsCompact R := (isCompact_closedBall _ _).inter_right closed
  have smooth (x) (hx : x ∈ R) := slopes_regular
    ((clockFactor_pos i).trans_le hx.2.2.1) (zero_lt_one.trans_le hx.2.2.2)
    (near (hx.2.1.trans_lt (half_lt_self hδ)))
  obtain ⟨H₁,t⟩ := Products.finite_cost compact (fun x hx => (smooth x hx).1) 10
  obtain ⟨H₂,p⟩ := Products.finite_cost compact (fun x hx => (smooth x hx).2.2) 10
  refine ⟨max H₁ H₂,t.pos.trans (le_max_left _ _),?_⟩
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, ε^5+M*ε < δ/2 :=
    (show ContinuousAt (fun x : ℝ => x^5+M*x) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using half_pos hδ)
  filter_upwards [fee.filter_mono nhdsWithin_le_nhds] with ε he
  intro x size arg fall
  have mem : short x ∈ R := ⟨by
    simpa only [Metric.mem_closedBall,dist_zero_right] using short_size big size,
    arg.trans he.le,fall,le_rfl⟩
  exact ⟨t.smooth _ mem,p.smooth _ mem,
    fun j hj => (t.bound _ mem _ hj).trans (le_max_left _ _),
    fun j hj => (p.bound _ mem _ hj).trans (le_max_right _ _)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} {z : Angles} {ε C B A a b τ M H : ℝ} {T q : Angles → ℝ}
    {F : X → Q} {J : X → ℝ} {K : X → Angles}


theorem priced_ten (he : ε ∈ Ioo 0 1) (hC : 0 ≤ C) (fee : |A| *C*ε ≤ M)
    (j : ℕ) (hj : 1 ≤ j) (h : j ≤ 10) :
    |A| *((j.factorial : ℝ)*C*1^j) ≤ (factor (10*M) / ε)^j := by
  have hM := (show 0 ≤ |A| *C*ε by have := he.1; positivity).trans fee
  have one : 1 ≤ factor (10*M)/ε :=
    (one_le_div he.1).mpr (he.2.le.trans (one_le_factor (by positivity)))
  apply le_trans _ (le_self_pow₀ one (by omega : j ≠ 0))
  apply (le_div_iff₀ he.1).mpr
  rw [one_pow,mul_one,show |A| *((j.factorial : ℝ)*C)*ε =
      (j.factorial : ℝ)*(|A| *C*ε) by ring]
  have fac : (j.factorial : ℝ) ≤ (10:ℕ).factorial := by exact_mod_cast Nat.factorial_le h
  refine (mul_le_mul fac fee (by have := he.1; positivity) (by positivity)).trans ?_
  norm_num [factor,Nat.factorial]
  linarith

theorem scaled_ten
    (he : ε ∈ Ioo 0 1) (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (time : ContDiff ℝ 10 T) (label : ContDiff ℝ 10 q)
    (inside : ∀ y, q y ∈ Ioo a b) (path : Jets 10 1 z (trajectory T q))
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (pay : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 11 → ‖iteratedFDeriv ℝ j f v‖ ≤ B)
    (fine : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 10 → ‖iteratedFDeriv ℝ j f v‖ ≤ C)
    (hC : 0 ≤ C) (fee : |A| *C*ε ≤ M) :
    Jets 10 (factor (10*M)/ε) z (fun v => A • follow T q f v) := by
  have reg := follow_smooth (n := 10) hτ lo time label inside sm pay
  refine ⟨reg.contDiffAt.const_smul A,?_⟩
  intro j hj h
  have s : (j : WithTop ℕ∞) ≤ 10 := by exact_mod_cast h
  rw [iteratedFDeriv_const_smul_apply' ((reg.of_le s).contDiffAt)]
  refine (norm_smul_le A (iteratedFDeriv ℝ j (follow T q f) z)).trans ?_
  rw [Real.norm_eq_abs]
  have price := follow_price hτ lo (time.of_le s) (label.of_le s) inside sm
    (fun v hv i hi => pay v hv i (hi.trans (Nat.succ_le_succ h)))
    (fun v hv i hi => fine v hv i (hi.trans h)) hC zero_le_one
    (z := z) (fun i pos hi => path.2 i pos (hi.trans h))
  exact (mul_le_mul_of_nonneg_left price (abs_nonneg _)).trans (priced_ten he hC fee j hj h)

theorem scaled_first
    (he : ε ∈ Ioo 0 1) (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (time : ContDiff ℝ 10 T) (label : ContDiff ℝ 10 q)
    (inside : ∀ y, q y ∈ Ioo a b) (path : Jets 10 1 z (trajectory T q))
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (pay : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j f v‖ ≤ B)
    (fine : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 11 → ‖iteratedFDeriv ℝ j f v‖ ≤ C)
    (hC : 0 ≤ C) (fee : |A| *C*ε ≤ B) :
    Jets 10 (factor (10*B)/ε) z (fun v => A • follow T q (fderiv ℝ f) v) := by
  have sm₁ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ f) v :=
    (sm v hv).fderiv_right (by simp)
  refine scaled_ten (B := B) he hτ lo time label inside path sm₁ ?_ ?_ hC fee
  · intro v hv j hj
    rw [norm_iteratedFDeriv_fderiv]
    exact pay v hv _ (Nat.succ_le_succ hj)
  · intro v hv j hj
    rw [norm_iteratedFDeriv_fderiv]
    exact fine v hv _ (Nat.succ_le_succ hj)


theorem short_jets
    (he : ε ∈ Ioo 0 1) (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (time : ContDiff ℝ 10 T) (label : ContDiff ℝ 10 q)
    (inside : ∀ y, q y ∈ Ioo a b) (path : Jets 10 1 z (trajectory T q))
    (hB : 0 ≤ B)
    (sf : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ F v)
    (sj : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ J v)
    (sk : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ K v)
    (field : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j F v‖ ≤ B)
    (gap : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j J v‖ ≤ B)
    (slant : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j K v‖ ≤ B)
    (fine : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 11 → ‖iteratedFDeriv ℝ j K v‖ ≤ B*ε^50) :
    Jets 10 (factor (10*B)/ε) z (fun v => short (sample ε T q F J K v)) := by
  have pos := he.1
  have one : |(1:ℝ)| *B*ε ≤ B := by
    rw [abs_one,one_mul]
    exact mul_le_of_le_one_right hB he.2.le
  have inverse : |ε⁻¹| *B*ε ≤ B := by
    rw [abs_of_pos (inv_pos.mpr he.1),mul_right_comm,inv_mul_cancel₀ pos.ne',one_mul]
  have small : |(ε^30)⁻¹| *(B*ε^50)*ε ≤ B :=
    (mul_le_of_le_one_right (by positivity) he.2.le).trans (scale_tilt he hB)
  have s := scaled_ten he hτ lo time label inside path sf
    (fun v hv j hj => field v hv j (by omega)) (fun v hv j hj => field v hv j (by omega)) hB one
  simp only [one_smul] at s
  have d := scaled_first he hτ lo time label inside path sj gap
    (fun v hv j hj => gap v hv j (by omega)) hB inverse
  have k := scaled_ten he hτ lo time label inside path sk
    (fun v hv j hj => slant v hv j (by omega)) (fun v hv j hj => fine v hv j (by omega))
    (by positivity) small
  have k₁ := scaled_first he hτ lo time label inside path sk slant fine (by positivity) small
  have ht : ‖et‖ ≤ 1 := by simp [et,Prod.norm_def]
  have hb : ‖ea‖ ≤ 1 := by simp [ea,Prod.norm_def]
  have hd : 0 ≤ factor (10*B)/ε :=
    div_nonneg (zero_le_one.trans (one_le_factor (by positivity))) pos.le
  exact (Jets.constant hd ε).pair (s.pair
    (((d.evaluate ht).pair (Jets.constant hd ((0:ℝ), (1:ℝ)))).pair
      (k.pair ((k₁.evaluate hb).pair (Jets.constant hd (0:Angles))))))

theorem absorb_ten (M H : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε^29*(((10:ℕ).factorial : ℝ)*H*(factor M/ε)^10) ≤ ε^16 := by
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), ε^3*((10:ℕ).factorial : ℝ)*H*factor M^10 < 1 :=
    (show ContinuousAt (fun x : ℝ => x^3*((10:ℕ).factorial : ℝ)*H*factor M^10) 0
      by fun_prop).eventually_lt continuousAt_const (by simp)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds] with ε he hs
  have pos := he.1
  calc
    _ = ε^16*(ε^3*((10:ℕ).factorial : ℝ)*H*factor M^10) := by
      rw [div_pow]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hs.le

#print axioms short_price
#print axioms short_jets
#print axioms absorb_ten
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
