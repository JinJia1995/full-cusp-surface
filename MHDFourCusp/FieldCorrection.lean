import MHDFourCusp.FieldSeparation
import MHDFourCusp.GeneralControl

/-!
# Time corrections that are uniform in the longitudinal field and the pressure profile
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

/-- The order-one term of the time depends on the initial data alone. -/
def shift (b : ℝ) (V : ℝ → ℝ) (q : ℝ) (i : Family) :=
  let τ := 1/(strength V q * weight b i)
  τ * B b (pulse V) i (label q i) + τ^2 * Q b (pulse V) i (label q i)

variable {b q : ℝ} {V : ℝ → ℝ}

def prediction (h : Shape V q) (hb : b ∈ fields) :=
  timingData hb (h.initial hb)

theorem leading (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    (prediction h hb i).τ = 1/(strength V q * weight b i) ∧
    (prediction h hb i).σ = shift b V q i ∧ (prediction h hb i).c = c b i ∧
    (prediction h hb i).ξ = i.sign * (q + V q / strength V q) := by
  unfold prediction
  refine ⟨?_,?_,rfl,?_⟩
  · rw [timingData_τ,arrival,h.rate_eq hb]
  · rw [timingData_σ,arrival,h.rate_eq hb]
    rfl
  · rw [timingData_ξ]
    exact h.offset hb i

section Compact
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {β x : I → ℝ} {F : I → ℝ → ℝ} {D : ℝ}
    (hb : ∀ s, β s ∈ fields) (hc : Continuous β)
    (h : ∀ s, Shape (F s) (x s))
    (hf : ∀ n, Continuous (jet (fun s => (h s).plane) n))
    (hs : ∀ s y, D < |y| → pulse (F s) y = 0)
include hb hc h hf hs

omit [CompactSpace I] in
theorem shift_continuous (i : Family) :
    Continuous fun s => shift (β s) (F s) (x s) i := by
  have e := (timing_continuous hb hc hs (fun s => (h s).initial (hb s)) hf i).2.2.1
  exact e.congr fun s => (leading (h s) (hb s) i).2.1

theorem shift_bound :
    ∃ S > (0:ℝ), ∀ s i, |shift (β s) (F s) (x s) i| ≤ S := by
  have e : ∀ᶠ S : ℝ in atTop, ∀ i s, |shift (β s) (F s) (x s) i| ≤ S := by
    rw [eventually_all]
    intro i
    obtain ⟨A,ha⟩ := isCompact_univ.exists_bound_of_continuousOn
      (shift_continuous hb hc h hf hs i).continuousOn
    filter_upwards [eventually_ge_atTop A] with B hB
    intro s
    rw [← Real.norm_eq_abs]
    exact (ha s (mem_univ _)).trans hB
  obtain ⟨S,sp,all⟩ := ((eventually_gt_atTop (0:ℝ)).and e).exists
  exact ⟨S,sp,fun s i => all i s⟩

end Compact

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.leading
#print axioms MHDFourCusp.MHD.General.SingleBump.shift_continuous
#print axioms MHDFourCusp.MHD.General.SingleBump.shift_bound
