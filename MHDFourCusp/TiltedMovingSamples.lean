import MHDFourCusp.TiltedMovingScale
import MHDFourCusp.TiltedMovingSpeed

/-!
# Physical bounds on the scaled contact samples

One common coefficient B dominates the physical jet estimates. The
tilt estimate is kept only through order eleven. Order twelve may be
large compared with the tilt scale.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et ea)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} {z : Angles} {n : ℕ} {ε C B A a b τ : ℝ} {T q : Angles → ℝ}
    {F : X → Q} {J : X → ℝ} {K : X → Angles}

theorem observed_three
    (hτ : 0 < τ) (lo : ∀ y, τ < T y) (inside : ∀ y, q y ∈ Ioo a b)
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (fine : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j f v‖ ≤ C)
    (z : Angles) :
    ‖follow T q f z‖ ≤ C ∧ ‖follow T q (fderiv ℝ f) z‖ ≤ C ∧
      ‖follow T q (fderiv ℝ (fderiv ℝ f)) z‖ ≤ C := by
  have sm₁ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ f) v :=
    (sm v hv).fderiv_right (by simp)
  have sm₂ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) v :=
    (sm₁ v hv).fderiv_right (by simp)
  have p₀ (v) (hv : v ∈ below T a b) := fine v hv 0 (by decide)
  have p₁ (v) (hv : v ∈ below T a b) := fine v hv (0+1) (by decide)
  have p₂ (v) (hv : v ∈ below T a b) := fine v hv (0+1+1) (by decide)
  have p₃ (v) (hv : v ∈ below T a b) := fine v hv (0+1+1+1) le_rfl
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at p₁ p₂ p₃
  simp_rw [norm_iteratedFDeriv_zero] at p₀
  exact ⟨follow_value hτ lo inside sm p₁ p₀ z,follow_value hτ lo inside sm₁ p₂ p₁ z,
    follow_value hτ lo inside sm₂ p₃ p₂ z⟩

theorem scaled_three (hn : n ≤ 9) (he : ε ∈ Ioo 0 1)
    (hτ : 0 < τ) (lo : ∀ y, τ < T y) (time : ContDiff ℝ n T) (label : ContDiff ℝ n q)
    (inside : ∀ y, q y ∈ Ioo a b) (path : Jets n 1 z (trajectory T q))
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (pay : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j f v‖ ≤ B)
    (fine : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 11 → ‖iteratedFDeriv ℝ j f v‖ ≤ C)
    (hC : 0 ≤ C) (fee : |A| *C*ε ≤ B) :
    Jets n (factor B/ε) z (fun v => A • follow T q f v) ∧
    Jets n (factor B/ε) z (fun v => A • follow T q (fderiv ℝ f) v) ∧
    Jets n (factor B/ε) z (fun v => A • follow T q (fderiv ℝ (fderiv ℝ f)) v) := by
  have sm₁ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ f) v :=
    (sm v hv).fderiv_right (by simp)
  have sm₂ (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) v :=
    (sm₁ v hv).fderiv_right (by simp)
  refine ⟨scaled hn he hτ lo time label inside path sm
    (fun v hv j hj => pay v hv j (by omega)) (fun v hv j hj => fine v hv j (by omega)) hC fee,
    scaled (B := B) hn he hτ lo time label inside path sm₁ ?_ ?_ hC fee,
    scaled (B := B) hn he hτ lo time label inside path sm₂ ?_ ?_ hC fee⟩
  · intro v hv j hj
    rw [norm_iteratedFDeriv_fderiv]
    exact pay v hv _ (by omega)
  · intro v hv j hj
    rw [norm_iteratedFDeriv_fderiv]
    exact fine v hv _ (by omega)
  · intro v hv j hj
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact pay v hv _ (by omega)
  · intro v hv j hj
    rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
    exact fine v hv _ (by omega)

theorem scale_tilt (he : ε ∈ Ioo 0 1) (hB : 0 ≤ B) :
    |(ε^30)⁻¹| *(B*ε^50) ≤ B := by
  have pos := pow_pos he.1 30
  rw [abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_comm (ε^30)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.1.le he.2.le (by decide)) hB

theorem sample_jets (hn : n ≤ 9) (he : ε ∈ Ioo 0 1)
    (hτ : 0 < τ) (lo : ∀ y, τ < T y) (time : ContDiff ℝ n T) (label : ContDiff ℝ n q)
    (inside : ∀ y, q y ∈ Ioo a b) (path : Jets n 1 z (trajectory T q))
    (hB : 0 ≤ B)
    (sf : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ F v)
    (sj : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ J v)
    (sk : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ K v)
    (field : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j F v‖ ≤ B)
    (gap : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j J v‖ ≤ B)
    (slant : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 12 → ‖iteratedFDeriv ℝ j K v‖ ≤ B)
    (fine : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 11 → ‖iteratedFDeriv ℝ j K v‖ ≤ B*ε^50) :
    Jets n (factor B/ε) z (sample ε T q F J K) := by
  have pos := he.1
  have one : |(1:ℝ)| *B*ε ≤ B := by
    rw [abs_one,one_mul]
    exact mul_le_of_le_one_right hB he.2.le
  have inverse : |ε⁻¹| *B*ε ≤ B := by
    rw [abs_of_pos (inv_pos.mpr he.1),mul_right_comm,inv_mul_cancel₀ pos.ne',one_mul]
  have small : |(ε^30)⁻¹| *(B*ε^50)*ε ≤ B :=
    (mul_le_of_le_one_right (by positivity) he.2.le).trans (scale_tilt he hB)
  have s := unit_scaled hn he hτ lo time label inside path sf
    (fun v hv j hj => field v hv j (by omega)) hB le_rfl
  have d := (scaled_three hn he hτ lo time label inside path sj gap
    (fun v hv j hj => gap v hv j (by omega)) hB inverse).2.1
  have dd := (scaled_three hn he hτ lo time label inside path sj gap
    (fun v hv j hj => gap v hv j (by omega)) hB one).2.2
  simp only [one_smul] at dd
  obtain ⟨k,k₁,k₂⟩ := scaled_three hn he hτ lo time label inside path sk slant fine
    (by positivity) small
  have ht : ‖et‖ ≤ 1 := by simp [et,Prod.norm_def]
  have hb : ‖ea‖ ≤ 1 := by simp [ea,Prod.norm_def]
  have hd : 0 ≤ factor B/ε := div_nonneg (zero_le_one.trans (one_le_factor hB)) pos.le
  exact (Jets.constant hd ε).pair (s.pair
    (((d.evaluate ht).pair (((dd.evaluate ht).evaluate hb).pair
      ((dd.evaluate hb).evaluate hb))).pair
        (k.pair ((k₁.evaluate hb).pair ((k₂.evaluate hb).evaluate hb)))))

theorem application_price {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : E →L[ℝ] G} {v : E} (hU : ‖U‖ ≤ B) (hv : ‖v‖ ≤ 1) : ‖U v‖ ≤ B :=
  (U.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hU)

theorem sample_size (he : ε ∈ Ioo 0 1)
    (hτ : 0 < τ) (lo : ∀ y, τ < T y) (inside : ∀ y, q y ∈ Ioo a b)
    (hB : 1 ≤ B)
    (sf : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ F v)
    (sj : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ J v)
    (sk : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ K v)
    (field : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j F v‖ ≤ B)
    (gap : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j J v‖ ≤ B)
    (fine : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j K v‖ ≤ B*ε^50)
    (z : Angles) (rate : |follow T q (fderiv ℝ J) z et| ≤ B*ε) :
    ‖sample ε T q F J K z‖ ≤ B := by
  have us := (observed_three hτ lo inside sf field z).1
  have J₂ := (observed_three hτ lo inside sj gap z).2.2
  obtain ⟨K₀,K₁,K₂⟩ := observed_three hτ lo inside sk fine z
  have ht : ‖et‖ ≤ 1 := by simp [et,Prod.norm_def]
  have hb : ‖ea‖ ≤ 1 := by simp [ea,Prod.norm_def]
  have scale {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : V}
      (hv : ‖v‖ ≤ B*ε^50) : ‖(ε^30)⁻¹ • v‖ ≤ B := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans
      (scale_tilt he (zero_le_one.trans hB))
  have sz₀ := scale (v := follow T q K z) K₀
  have sz₁ := scale (v := follow T q (fderiv ℝ K) z) K₁
  have sz₂ := scale (v := follow T q (fderiv ℝ (fderiv ℝ K)) z) K₂
  have time : ‖(ε⁻¹ • follow T q (fderiv ℝ J) z) et‖ ≤ B := by
    change ‖ε⁻¹ * follow T q (fderiv ℝ J) z et‖ ≤ B
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr he.1),inv_mul_le_iff₀ he.1,mul_comm ε]
    exact rate
  have size : ‖ε‖ ≤ B := by rw [Real.norm_eq_abs,abs_of_pos he.1]; exact he.2.le.trans hB
  have prod {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
      {v : V} {w : W} (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) : ‖(v,w)‖ ≤ B := by
    rw [Prod.norm_def]
    exact max_le hv hw
  exact prod size (prod us (prod (prod time (prod
    (application_price (application_price J₂ ht) hb)
    (application_price (application_price J₂ hb) hb))) (prod sz₀ (prod
    (application_price sz₁ hb) (application_price (application_price sz₂ hb) hb)))))

#print axioms sample_jets
#print axioms sample_size
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
