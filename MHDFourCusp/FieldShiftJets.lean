import MHDFourCusp.FieldTimeJets
import MHDFourCusp.FieldSmooth

/-!
# Joint continuity of every field derivative of the time shift
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] {V : I → ℝ → ℝ} {q : I → ℝ}
    {D : ℝ} {f : ℝ → ℝ}
    (h : ∀ s, Shape (V s) (q s))
    (hj : ∀ n, Continuous (jet (fun s => (h s).plane) n))
    (hs : ∀ s y, D < |y| → pulse (V s) y = 0)
include h hj hs

theorem strength_continuous : Continuous fun s => strength (V s) (q s) := by
  have e := rate_continuous (b := fun _ : I => b₀) (fun _ => critical_mem) continuous_const
    hs (fun s => (h s).initial critical_mem) hj .rightFast
  refine (e.div_const (weight b₀ .rightFast)).congr fun s => ?_
  dsimp
  rw [(h s).rate_eq critical_mem,mul_div_cancel_right₀ _ (weight_pos critical_mem _).ne']

theorem time_jets (hf : ContDiff ℝ ∞ f) (hb : ∀ z, f z ∈ fields)
    (i : Family) :
    LabelJets fun s x => 1/(strength (V s) (q s)*weight (f x) i) := by
  have ht : ContDiff ℝ ∞ (fun x => (weight (f x) i)⁻¹) :=
    (weight_parameter hf hb i).inv (fun x => (weight_pos (hb x) i).ne')
  have hm := (strength_continuous h hj hs).inv₀ fun s => (h s).amplitude.ne'
  simp_rw [one_div,mul_inv]
  exact (LabelJets.const hm).mul (fixed ht)

theorem shift_jets (hf : ContDiff ℝ ∞ f) (hb : ∀ z, f z ∈ fields)
    (i : Family) :
    LabelJets fun s x => shift (f x) (V s) (q s) i := by
  have hl := label_continuous (b := fun _ : I => b₀) (fun _ => critical_mem)
    continuous_const hs (fun s => (h s).initial critical_mem) hj i
  have hp := profile_jets (fun s => (h s).plane) hj
  have hd (s y) (hy : |D| < |y|) := hs s y ((le_abs_self _).trans_lt hy)
  have ht := time_jets h hj hs hf hb i
  simp only [shift,pow_two]
  exact (ht.mul (spacing_jets hf hb hp hl i)).add
    ((ht.mul ht).mul (correction_jets hf hb (fun s => (h s).plane) hp hl (abs_nonneg D) hd i))

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.strength_continuous
#print axioms MHDFourCusp.MHD.General.SingleBump.time_jets
#print axioms MHDFourCusp.MHD.General.SingleBump.shift_jets
