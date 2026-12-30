import MHDFourCusp.WholeTrace
import MHDFourCusp.DifferenceCurrent

/-!
# Comparison of two Cartesian MHD solutions

The initial square integral is the only integrability hypothesis.
The graph need not be a time slice. The solution is allowed to
depend on both transverse coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open Divergence (Field SolvesAt)
open scoped ContDiff

def periodic (U : Field) :=
  ∀ i : Fin 2, Function.Periodic U ((2*Real.pi) • vec (.y i))

def square (R : ℝ → ℝ) (s : ℝ) (W : Field) (z : Space) :=
  ‖W (push R (event s z))‖^2

def normSq (R : ℝ → ℝ) (s : ℝ) (W : Field) := ∫ z in cylinder, square R s W z

structure Solution (K : Set State) (R : ℝ → ℝ) (θ : ℝ) (U : Field) : Prop where
  values : under R θ (fun x => U x ∈ K)
  smooth : under R θ (fun x => ContDiffAt ℝ 1 U x)
  equation : under R θ (SolvesAt U)
  periods : periodic U

variable {U V W : Field} {R G : ℝ → ℝ} {K : Set State} {θ s c C κ L : ℝ}

theorem periodic.sub (u : periodic U) (v : periodic V) : periodic (U - V) :=
  fun i x => by simp only [Pi.sub_apply,u i x,v i x]

theorem cont_square (hr : Region R) (hw : under R θ (fun x => ContDiffAt ℝ 1 W x))
    (hs : s ∈ Icc 0 θ) : ContinuousOn (square R s W) cylinder := fun z hz =>
  (((hw s hs z hz).continuousAt.comp (f := fun z => push R (event s z))
    (push_continuous hr s).continuousAt).norm.pow 2).continuousWithinAt

theorem squeeze {f g : Space → ℝ} (hf : ContinuousOn f cylinder) (hn : ∀ z ∈ cylinder, 0 ≤ f z)
    (hg : IntegrableOn g cylinder) (hle : ∀ z ∈ cylinder, f z ≤ g z) :
    IntegrableOn f cylinder ∧ (∫ z in cylinder, f z) ≤ ∫ z in cylinder, g z := by
  have hi : IntegrableOn f cylinder :=
    Integrable.mono' hg (hf.aestronglyMeasurable measurable_cylinder)
      (ae_restrict_of_forall_mem measurable_cylinder (fun z hz => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hn z hz)]; exact hle z hz))
  exact ⟨hi,setIntegral_mono_on hi hg measurable_cylinder hle⟩

namespace CurrentBounds
variable (a : CurrentBounds K c C)
include a

theorem along (hr : Region R) (ht : θ ∈ Icc (0:ℝ) 1) (hg : Continuous G)
    (u : Solution K R θ U) (v : Solution K R θ V)
    (hu : under R θ (fun x => SpatialBound U x (G (clock x))))
    (hv : under R θ (fun x => SpatialBound V x (G (clock x)))) :
    Along R (fun t => C * G t) θ (current U (U-V)) := by
  refine ⟨ht,hr,continuous_const.mul hg,?_,?_,?_,?_⟩
  · exact fun t h z k => a.smooth (u.values t h z k) (u.smooth t h z k) (v.smooth t h z k)
  · exact fun i => current_periodic (u.periods i) ((u.periods.sub v.periods) i) _
  · exact fun t h z k => a.speed (u.values t h z k) _
  · intro t h z k
    exact a.difference (u.values t h z k) (v.values t h z k)
      ((u.smooth t h z k).differentiableAt (by decide))
      ((v.smooth t h z k).differentiableAt (by decide))
      (u.equation t h z k) (v.equation t h z k)
      ((norm_nonneg _).trans (hu t h z k 0)) (hu t h z k) (hv t h z k)

theorem initial (u : Solution K R θ U)
    (h : Along R G θ (current U W)) (hi : IntegrableOn (square R 0 W) cylinder) :
    IntegrableOn (trace R 0 (current U W)) cylinder ∧
      (∫ z in cylinder, trace R 0 (current U W) z) ≤ C * normSq R 0 W := by
  have ht := left_mem_Icc.mpr h.time.1
  have hg : IntegrableOn (fun z => C * square R 0 W z) cylinder := Integrable.const_mul hi _
  have he := squeeze (h.continuous ht) (fun _ hz => h.nonneg ht hz) hg
    (fun _ hz => a.upper (u.values _ ht _ hz) W)
  rwa [integral_const_mul] at he

theorem final (u : Solution K R θ U) (hw : under R θ (fun x => ContDiffAt ℝ 1 W x))
    (h : Along R G θ (current U W)) (hi : IntegrableOn (trace R θ (current U W)) cylinder) :
    IntegrableOn (square R θ W) cylinder ∧
      normSq R θ W ≤ c⁻¹ * (∫ z in cylinder, trace R θ (current U W) z) := by
  have ht := right_mem_Icc.mpr h.time.1
  have hg : IntegrableOn (fun z => c⁻¹ * trace R θ (current U W) z) cylinder :=
    Integrable.const_mul hi _
  have he := squeeze (cont_square h.graph hw ht) (fun _ _ => sq_nonneg _) hg
    (fun _ hz => (le_inv_mul_iff₀ a.lower_pos).mpr (a.lower (u.values _ ht _ hz) W))
  rwa [integral_const_mul] at he

theorem comparison (u : Solution K R θ U) (hw : under R θ (fun x => ContDiffAt ℝ 1 W x))
    (h : Along R G θ (current U W)) (hr : ∀ y, R y ≤ L) (hk : 0 < κ)
    (hd : ∀ t ∈ Icc 0 L, κ ≤ damp G t) (hi : IntegrableOn (square R 0 W) cylinder) :
    IntegrableOn (square R θ W) cylinder ∧
      normSq R θ W ≤ (8*C/c) * κ⁻¹ * normSq R 0 W := by
  obtain ⟨he,h₁⟩ := a.initial u h hi
  obtain ⟨hs,h₂⟩ := h.compare hr hk hd he
  obtain ⟨hf,h₃⟩ := a.final u hw h hs
  refine ⟨hf,h₃.trans ?_⟩
  have h₄ := h₂.trans (div_le_div_of_nonneg_right h₁ (by positivity))
  exact (mul_le_mul_of_nonneg_left h₄ (inv_nonneg.mpr a.lower_pos.le)).trans_eq (by ring)

end CurrentBounds
end MHDFourCusp.MHD.CartesianEnergy
end
