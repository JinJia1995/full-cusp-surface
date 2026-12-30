import MHDFourCusp.GeneralSpectrum

/-!
# First and second derivatives along a fixed direction
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → E} {a b u v : E}

/-- Values of the first two derivatives at zero. -/
structure Twice (f : ℝ → E) (a b : E) : Prop where
  around : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t
  first : HasDerivAt f a 0
  second : HasDerivAt (deriv f) b 0

theorem Twice.of_smooth (hf : ContDiffAt ℝ ∞ f 0) (ha : HasDerivAt f a 0) :
    Twice f a (deriv (deriv f) 0) := by
  refine ⟨?_,ha,?_⟩
  · filter_upwards [(hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
      with t ht using ht.differentiableAt le_rfl
  · have hd := (hf.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := (1:ℝ)))
    exact (hd.differentiableAt (by simp)).hasDerivAt

theorem Twice.congr (h : Twice f a b) (e : g =ᶠ[𝓝 (0:ℝ)] f) :
    Twice g a b := by
  refine ⟨?_,h.first.congr_of_eventuallyEq e,h.second.congr_of_eventuallyEq e.deriv⟩
  filter_upwards [h.around,e.eventuallyEq_nhds] with t ht he using ht.congr_of_eventuallyEq he

theorem Twice.add (h : Twice f a b) (k : Twice g u v) :
    Twice (fun t => f t + g t) (a+u) (b+v) := by
  refine ⟨?_,h.first.add k.first,(h.second.add k.second).congr_of_eventuallyEq ?_⟩
  · filter_upwards [h.around,k.around] with t hf hg using hf.add hg
  · filter_upwards [h.around,k.around] with t hf hg using deriv_add hf hg

theorem Twice.sub (h : Twice f a b) (k : Twice g u v) :
    Twice (fun t => f t - g t) (a-u) (b-v) := by
  refine ⟨?_,h.first.sub k.first,(h.second.sub k.second).congr_of_eventuallyEq ?_⟩
  · filter_upwards [h.around,k.around] with t hf hg using hf.sub hg
  · filter_upwards [h.around,k.around] with t hf hg using deriv_sub hf hg

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.of_smooth
#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.congr
#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.add
#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.sub
