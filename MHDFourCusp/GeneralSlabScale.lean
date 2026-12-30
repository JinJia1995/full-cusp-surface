import MHDFourCusp.GeneralSlabUnit

/-!
# Local physical disks at a prescribed time scale

Evaluate the same local solution operator on each translated and
dilated trace. Equal translated data produce identical rescaled
solutions. The parameter can therefore be an arbitrary positive real.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.General.Slab
open Cusp Set Filter Topology
open PressureEnergy (Point Space)
open PressureWord.Top.Joint.Collar (zoom zoom_word)
open PressureWord.Top.Joint.Fiber (atLabel)
open PressureWord.Top.Joint.Fiber.CollarInverse (dilation)
open PressureRows (D HasD)
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {v : Field} {f : Space → State} {x : Space} {b r ρ C σ T : ℝ} {m : ℕ}

def inward (σ : ℝ) (x : Space) (p : Point) := σ⁻¹ • (p-Cartesian.spatial 2 x)

theorem inward_smooth (σ : ℝ) (x : Space) : ContDiff ℝ ∞ (inward σ x) :=
  contDiff_const.smul (contDiff_id.sub contDiff_const)

theorem inward_time (σ : ℝ) (x : Space) (p : Point) :
    Cartesian.time 2 (inward σ x p) = σ⁻¹ * Cartesian.time 2 p := by
  rw [inward,map_smul,map_sub,show Cartesian.time 2 (Cartesian.spatial 2 x) = 0 from rfl,
    sub_zero,smul_eq_mul]

theorem inward_space (σ : ℝ) (x : Space) (p : Point) :
    Cartesian.spaceProj 2 (inward σ x p) = σ⁻¹ • (Cartesian.spaceProj 2 p-x) := by
  rw [inward,map_smul,map_sub,Cartesian.spaceProj_spatial]

theorem inward_solves (σ : ℝ) (x : Space) {p : Point}
    (hv : ContDiff ℝ ∞ v) (hs : SolvesAt v (inward σ x p)) : SolvesAt (v ∘ inward σ x) p := by
  have deriv (a : Point) :
      fderiv ℝ (v ∘ inward σ x) p a = σ⁻¹ • fderiv ℝ v (inward σ x p) a := by
    have hd : HasD p a id a := ⟨differentiableAt_id,by simp [D]⟩
    have inner : HasD p a (inward σ x) (σ⁻¹ • a) :=
      ((HasD.const p a σ⁻¹).smul (hd.sub (HasD.const p a (Cartesian.spatial 2 x)))).change (by simp)
    exact ((HasD.eval (hv.differentiable (by simp) _) _).comp inner).value.trans (map_smul _ _ _)
  refine ⟨hs.1,?_⟩
  have hz := congrArg (σ⁻¹ • ·) hs.2
  simp only [Function.comp_apply,residual,Divergence.spatial,deriv,map_smul]
  simpa only [residual,Divergence.spatial,smul_add,Finset.smul_sum,smul_zero] using hz

theorem inward_word (σ : ℝ) (x : Space) (p : Point) (hv : ContDiff ℝ ∞ v)
    (α : PressureWord.Word) :
    PressureWord.jet α (v ∘ inward σ x) p =
      (σ⁻¹)^α.length • PressureWord.jet α v (inward σ x p) := by
  have h := (hv.comp (inward_smooth σ x)).contDiffAt (x := p)
  have eq : (fun y => (1:ℝ) • (v ∘ inward σ x) (zoom p 1 y)) =
      fun y => (1:ℝ) • v (zoom (inward σ x p) σ⁻¹ y) := by
    funext y
    simp only [zoom,inward,one_smul,Function.comp_apply,add_sub_right_comm,smul_add]
  have lhs := zoom_word h 1 1 α
  rw [eq,zoom_word hv.contDiffAt,one_pow,one_mul,one_mul,one_smul] at lhs
  exact lhs.symm

def sample (f : Space → State) (σ : ℝ) (x : Space) (y : Space) := f (x+σ • y)

structure Disk (f : Space → State) (b r T σ C : ℝ) (m : ℕ) (x : Space) (u : Field) : Prop where
  smooth : ContDiff ℝ ∞ u
  trace : ∀ p, Cartesian.time 2 p = 0 → ‖Cartesian.spaceProj 2 p-x‖ < σ/2 →
    u p = f (Cartesian.spaceProj 2 p)
  live : ∀ p, Cartesian.time 2 p ∈ Ico 0 T → ‖Cartesian.spaceProj 2 p-x‖ < σ/2 →
    u p ∈ Metric.ball (background b) r ∧ SolvesAt u p ∧
      ∀ α : PressureWord.Word, 1 ≤ α.length → α.length ≤ m →
        ‖PressureWord.jet α u p‖ ≤ (σ⁻¹)^α.length*C

theorem UnitPatch.disk (h : UnitPatch (sample f σ x) b r ρ C m v)
    (hσ : 0 < σ) (ht : T ≤ σ*ρ) : Disk f b r T σ C m x (v ∘ inward σ x) := by
  have near (p) (hp : ‖Cartesian.spaceProj 2 p-x‖ < σ/2) :
      ‖Cartesian.spaceProj 2 (inward σ x p)‖ < 1/2 := by
    rw [inward_space,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hσ),inv_mul_lt_iff₀ hσ]
    rwa [← mul_div_assoc,mul_one]
  refine ⟨h.smooth.comp (inward_smooth σ x),?_,?_⟩
  · intro p hz hp
    rw [Function.comp_apply,h.trace _ (by rw [inward_time,hz,mul_zero]) (near p hp),sample,
      inward_space,smul_inv_smul₀ hσ.ne',add_sub_cancel]
  intro p htime hp
  have inside : Cartesian.time 2 (inward σ x p) ∈ Ico 0 ρ := by
    rw [inward_time]
    exact ⟨mul_nonneg (inv_pos.mpr hσ).le htime.1,(inv_mul_lt_iff₀ hσ).mpr (htime.2.trans_le ht)⟩
  obtain ⟨safe,sol,fee⟩ := h.live _ inside (near _ hp)
  refine ⟨safe,inward_solves σ x h.smooth sol,?_⟩
  intro α ha hm
  rw [inward_word σ x p h.smooth,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (fee α ha hm) (by positivity)

/-- Selecting the operator as a function of the rescaled trace also
gives periodicity, with no uniqueness assertion outside the disk. -/
theorem disks
    (hσ : 0 < σ) (ht : T ≤ σ*ρ)
    (operator : ∀ g : Space → State, SmallSlice g m b r → ∃ v, UnitPatch g b r ρ C m v)
    (hf : ContDiff ℝ ∞ f)
    (data : ∀ x, dist (f x) (background b) < min (r/2) (1/16) ∧
      ∀ n, 1 ≤ n → n ≤ m+6 → σ^n*‖iteratedFDeriv ℝ n f x‖ < min (r/2) (1/16)) :
    ∃ u : Space → Field, (∀ x, Disk f b r T σ C m x (u x)) ∧
      ∀ a, Function.Periodic f a → ∀ x p, u (x+a) (p+Cartesian.spatial 2 a) = u x p := by
  classical
  have small (x) : SmallSlice (sample f σ x) m b r := by
    refine ⟨hf.comp (contDiff_const.add (contDiff_const.smul contDiff_id)),fun y =>
      ⟨(data _).1,?_⟩⟩
    intro n hn hn'
    have fee := (data (x+σ • y)).2 n hn hn'
    exact (dilation f x y hσ n).trans ((lt_min_iff.mp fee).2.le.trans (by norm_num))
  let V := fun g => if h : SmallSlice g m b r then Classical.choose (operator g h) else (0:Field)
  have take (x) : UnitPatch (sample f σ x) b r ρ C m (V (sample f σ x)) := by
    unfold V
    rw [dif_pos (small x)]
    exact Classical.choose_spec (operator _ (small x))
  refine ⟨fun x => V (sample f σ x) ∘ inward σ x,fun x => (take x).disk hσ ht,?_⟩
  intro a loop x p
  have same : sample f σ (x+a) = sample f σ x := by
    funext y
    rw [sample,sample,add_right_comm,loop]
  simp only [Function.comp_apply,same,inward,map_add,add_sub_add_right_eq_sub]

end MHDFourCusp.MHD.General.Slab
end
#print axioms MHDFourCusp.MHD.General.Slab.UnitPatch.disk
#print axioms MHDFourCusp.MHD.General.Slab.disks
