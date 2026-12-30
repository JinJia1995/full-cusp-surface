import MHDFourCusp.CylinderExhaustion

/-!
# Global integral comparison for a physical current

The statement applies to any solution on a regular subgraph.
The radius used to cut off the current is chosen after fixing
the target cell.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open scoped ContDiff

def under (R : ℝ → ℝ) (θ : ℝ) (P : Point → Prop) :=
  ∀ s ∈ Icc 0 θ, ∀ z ∈ cylinder, P (push R (event s z))

structure Along (R G : ℝ → ℝ) (θ : ℝ) (F : Flux) : Prop where
  time : θ ∈ Icc (0:ℝ) 1
  graph : Region R
  coeff : Continuous G
  smooth : under R θ (fun x => ∀ j, ContDiffAt ℝ 1 (F j) x)
  periodic : ∀ i, Function.Periodic (F (.y i)) ((2*Real.pi) • vec (.y i))
  speed : under R θ (fun x => |F .a x| ≤ 7/4 * F .t x)
  estimate : under R θ (fun x => totalDiv F x ≤ G (clock x) * F .t x)

variable {R G : ℝ → ℝ} {F : Flux} {H θ κ L : ℝ} {z : Space}

namespace Along
variable (a : Along R G θ F)
include a

theorem localize (h : 0 ≤ H) : Comparison (tube h a.time.1) R G F := by
  refine ⟨a.graph,a.coeff,?_,?_,?_,?_⟩
  · exact fun _ hs _ hz => a.smooth _ hs _ (cell_subset _ hz)
  · intro i
    rw [tube_shift]
    exact a.periodic i
  · exact fun _ hs _ hz => a.speed _ hs _ (cell_subset _ hz)
  · exact fun _ hs _ hz => a.estimate _ hs _ (cell_subset _ hz)

theorem continuous {s : ℝ} (hs : s ∈ Icc 0 θ) : ContinuousOn (trace R s F) cylinder :=
  fun z hz => ((a.smooth s hs z hz .t).continuousAt.comp (f := fun z => push R (event s z))
    (push_continuous a.graph s).continuousAt).continuousWithinAt

theorem nonneg {s : ℝ} (hs : s ∈ Icc 0 θ) {z : Space} (hz : z ∈ cylinder) :
    0 ≤ trace R s F z := density_pos (a.speed s hs z hz)

theorem finite (hr : ∀ y, R y ≤ L) (hk : 0 < κ)
    (hw : ∀ t ∈ Icc 0 L, κ ≤ damp G t)
    (hi : IntegrableOn (trace R 0 F) cylinder) (M : ℝ) (hm : 0 ≤ M) :
    (∫ z in cell M, trace R θ F z) ≤ (∫ z in cylinder, trace R 0 F z) / (κ*(1/8)) := by
  let H := 1+2*L+M
  have hl := (a.graph.positive 0).trans (hr 0)
  have hh : 0 ≤ H := by unfold H; positivity
  have ht (z : Space) : θ * R (z 0) ∈ Icc 0 L :=
    ⟨mul_nonneg a.time.1 (a.graph.positive _),
      (mul_le_of_le_one_left (a.graph.positive _) a.time.2).trans (hr _)⟩
  have inc : cell M ⊆ cell (H+1) := cells (by unfold H; linarith only [hl])
  have hc : ∀ z ∈ cell M, 1 + 2*(θ*R (z 0)) + |z 0| ≤ H := by
    intro z hz
    unfold H
    linarith only [(ht z).2,(mem_cell.mp hz).1]
  have hf := (a.localize hh).finite (tube_section hh a.time) hk.le
    (fun z _ => hw _ (ht z)) (S := cell M) measurableSet_Icc inc hc
  rw [le_div_iff₀ (by positivity : 0 < κ*(1/8)),mul_comm]
  exact hf.trans (integral_mono_measure (Measure.restrict_mono (cell_subset (H+1)) le_rfl)
    (ae_restrict_of_forall_mem measurable_cylinder
      (fun _ hz => a.nonneg (left_mem_Icc.mpr a.time.1) hz)) hi)

theorem compare (hr : ∀ y, R y ≤ L) (hk : 0 < κ)
    (hw : ∀ t ∈ Icc 0 L, κ ≤ damp G t)
    (hi : IntegrableOn (trace R 0 F) cylinder) :
    IntegrableOn (trace R θ F) cylinder ∧
    (∫ z in cylinder, trace R θ F z) ≤ (∫ z in cylinder, trace R 0 F z) / (κ*(1/8)) :=
  exhaust_bound (a.continuous (right_mem_Icc.mpr a.time.1))
    (fun _ hz => a.nonneg (right_mem_Icc.mpr a.time.1) hz) (a.finite hr hk hw hi)

end Along

theorem polynomial {B L : ℝ} (hb : 0 < B) (hl : 0 < L) :
    ∃ n : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ τ : Family → ℝ,
      (∀ i, 0 ≤ τ i ∧ τ i ≤ L/ε) →
      ∀ {R F θ}, Along R (RegularCost.majorant ε B τ) θ F →
      (∀ y, R y ≤ L/ε) → IntegrableOn (trace R 0 F) cylinder →
        IntegrableOn (trace R θ F) cylinder ∧
        (∫ z in cylinder, trace R θ F z) ≤ (∫ z in cylinder, trace R 0 F z) / (ε^n*(1/8)) := by
  obtain ⟨n,hn⟩ := uniform_damping hb hl
  refine ⟨n,?_⟩
  filter_upwards [self_mem_nhdsWithin,hn] with ε he hw τ ht R F θ a hr hi
  exact a.compare hr (pow_pos (show 0 < ε from he) n) (hw τ ht) hi

end MHDFourCusp.MHD.CartesianEnergy
end
