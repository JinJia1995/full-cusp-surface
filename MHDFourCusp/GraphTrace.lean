import MHDFourCusp.GraphComparison

/-!
# Traces on bounded parts of a graph

We undo the time weight only on the target. The denominator in
the resulting estimate depends on the physical time integral,
not on any derivative of the graph of order two or higher.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open scoped ContDiff

def trace (R : ℝ → ℝ) (t : ℝ) (F : Flux) (z : Space) := F .t (push R (event t z))

@[simp] theorem trace_zero (R : ℝ → ℝ) (F : Flux) (z : Space) :
    trace R 0 F z = F .t (event 0 z) := by simp only [trace,push_event,zero_mul]

variable {b : Box} {R G : ℝ → ℝ} {F : Flux} {H κ : ℝ} {x : Point} {z : Space}

theorem push_continuous (hr : Region R) (t : ℝ) :
    Continuous (fun z => push R (event t z)) :=
  (push_smooth hr.smooth).continuous.comp
    (continuous_const.smul continuous_const |>.add (Cartesian.spatial 2).continuous)

namespace Comparison
variable (a : Comparison b R G F)
include a

theorem continuous {t : ℝ} (ht : t ∈ Icc b.start b.stop) :
    ContinuousOn (trace R t F) (Icc b.lo b.hi) := fun z hz =>
  ((a.smooth t ht z hz .t).continuousAt.comp (f := fun z => push R (event t z))
    (push_continuous a.graph t).continuousAt).continuousWithinAt

theorem initial (s : Section b H) :
    b.mass (transport R G H F .t) b.start ≤ ∫ z in Icc b.lo b.hi, trace R 0 F z := by
  have h₀ := left_mem_Icc.mpr b.time
  have h₁ : 0 ∈ Icc b.start b.stop := by rw [← s.zero]; exact h₀
  apply setIntegral_mono_on (((a.transformed H).joint .t).integrable h₀)
    (a.continuous h₁).integrableOn_Icc measurableSet_Icc
  intro z hz
  have hp := density_pos (a.speed _ h₁ z hz)
  rw [s.zero,transport_t,clock_push,clock_event,zero_mul,damp_zero,mul_one]
  change b.weight z * (mask H (push R (event 0 z)) * (F .t (push R (event 0 z)) -
    clock (event 0 z) * _ * _)) ≤ F .t (push R (event 0 z))
  rw [clock_event,zero_mul,zero_mul,sub_zero]
  by_cases hh : |z 0| < H
  · rw [Box.weight,s.center _ hh,one_pow,one_mul]
    exact mul_le_of_le_one_left hp (mask_bounds _ _).2
  have he := outside (H := H) (x := push R (event 0 z)) (by simp)
    (by rw [axis_push,axis_event]; exact le_of_not_gt hh)
  rw [he,zero_mul,mul_zero]
  exact hp

theorem target_pos (s : Section b H) (hz : z ∈ Icc b.lo b.hi) :
    0 ≤ b.weight z * transport R G H F .t (event b.stop z) := by
  have ht := right_mem_Icc.mpr b.time
  have hc : clock (event b.stop z) ∈ Icc (0:ℝ) 1 := by
    rw [clock_event]; exact s.interval ht
  have h := a.speed _ ht z hz
  have hf := (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/8) (density_pos h)).trans (tilt h a.graph hc)
  rw [transport_t]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (mask_bounds _ _).1 (damp_pos _ _).le) hf)

theorem target (s : Section b H) (hz : z ∈ Icc b.lo b.hi)
    (hc : 1 + 2 * (b.stop * R (z 0)) + |z 0| ≤ H)
    (hk : 0 ≤ κ) (hw : κ ≤ damp G (b.stop * R (z 0))) :
    (κ * (1/8)) * trace R b.stop F z ≤
      b.weight z * transport R G H F .t (event b.stop z) := by
  have ht := right_mem_Icc.mpr b.time
  have h₀ : clock (event b.stop z) ∈ Icc (0:ℝ) 1 := by
    rw [clock_event]; exact s.interval ht
  have h := a.speed _ ht z hz
  have hn := density_pos h
  have h₁ := mul_nonneg (s.interval ht).1 (a.graph.positive (z 0))
  have h₂ : |z 0| < H := by linarith only [hc,h₁]
  have h₃ : mask H (push R (event b.stop z)) = 1 := by
    apply core
    rwa [axis_push,clock_push,axis_event,clock_event]
  rw [Box.weight,s.center _ h₂,one_pow,one_mul,transport_t,h₃,one_mul,clock_push,clock_event,
    axis_event,mul_assoc]
  exact mul_le_mul hw (tilt h a.graph h₀) (mul_nonneg (by norm_num) hn) (hk.trans hw)

theorem finite (s : Section b H) (hk : 0 ≤ κ)
    (hw : ∀ z ∈ Icc b.lo b.hi, κ ≤ damp G (b.stop * R (z 0)))
    {S : Set Space} (hs : MeasurableSet S) (hi : S ⊆ Icc b.lo b.hi)
    (hc : ∀ z ∈ S, 1 + 2 * (b.stop * R (z 0)) + |z 0| ≤ H) :
    (κ * (1/8)) * (∫ z in S, trace R b.stop F z) ≤ ∫ z in Icc b.lo b.hi, trace R 0 F z := by
  have ht := right_mem_Icc.mpr b.time
  have h₀ := ((a.transformed H).joint .t).integrable ht
  have h₁ : IntegrableOn (trace R b.stop F) S := (a.continuous ht).integrableOn_Icc.mono_set hi
  have h₂ : IntegrableOn (fun z => (κ * (1/8)) * trace R b.stop F z) S :=
    Integrable.const_mul h₁ _
  have h₃ := setIntegral_mono_on h₂ (h₀.mono_set hi) hs
    (fun z hz => a.target s (hi hz) (hc _ hz) hk (hw _ (hi hz)))
  rw [integral_const_mul] at h₃
  refine h₃.trans (le_trans ?_ ((a.mass s).trans (a.initial s)))
  exact integral_mono_measure (Measure.restrict_mono hi le_rfl)
    (ae_restrict_of_forall_mem measurableSet_Icc (fun _ hz => a.target_pos s hz)) h₀

end Comparison
end MHDFourCusp.MHD.CartesianEnergy
end
