import MHDFourCusp.EntranceLowerClockProduct
import MHDFourCusp.RecoveryProductDensity

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Axis D dy)
open scoped ContDiff

/-- The clock bound in the actual lower-source estimate does not
use any derivative of the MHD state. On a compact clock domain it
is a consequence of the prescribed smooth lapse being nonzero.
The constant is common to every solution using this same clock. -/
theorem entrance_clock_uniform
    (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (N : ℕ)
    {K : Set Point} (hK : IsCompact K)
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) (hn : ∀ x ∈ K, g x ≠ 0) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ x ∈ K, ∀ (ν : ClockBranch) (β : Word),
      β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (fun j : Axis => t y * D (dy j) g y) ν)) x‖ ≤ Γ := by
  let I := insert ([] : Word) (Hierarchy.positive N)
  let a (y : Point) (j : Axis) := t y * D (dy j) g y
  let f (ν : ClockBranch) :=
    clockScalar (F := Grad Q →L[ℝ] Rows) (fun y => clockWeight (g y) (a y) ν)
  let B (y : Point) := ∑ ν : ClockBranch, ∑ β ∈ I, ‖jet β (f ν) y‖
  have ha (x : Point) (hx : x ∈ K) (j : Axis) :
      ContDiffAt ℝ ∞ (fun y => a y j) x := by
    change ContDiffAt ℝ ∞ (fun y => t y * step (sideIndex j) g y) x
    exact t.contDiff.contDiffAt.mul (step_smooth (hg x hx) (sideIndex j))
  have hs (x : Point) (hx : x ∈ K) (ν : ClockBranch) :
      ContDiffAt ℝ ∞ (f ν) x :=
    (clockWeight_smooth g a x (hg x hx) (hn x hx) (ha x hx) ν).smul contDiffAt_const
  have csum {ι : Type} [DecidableEq ι] (s : Finset ι) (b : ι → Point → ℝ)
      (x : Point) (h : ∀ i ∈ s, ContinuousAt (b i) x) :
      ContinuousAt (fun y => ∑ i ∈ s, b i y) x := by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : Point => (0:ℝ)) x)
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
  have hc : ContinuousOn B K := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact csum Finset.univ (fun ν y => ∑ β ∈ I, ‖jet β (f ν) y‖) x
      (fun ν _ => csum I (fun β y => ‖jet β (f ν) y‖) x
        (fun β _ => (jet_smooth (hs x hx ν) β).continuousAt.norm))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro x hx ν β hβ
  have hmem : β ∈ I := by
    cases β with
    | nil => exact Finset.mem_insert_self _ _
    | cons j γ => exact Finset.mem_insert_of_mem (positive_mem (by simp) hβ)
  have h1 : ‖jet β (f ν) x‖ ≤ ∑ w ∈ I, ‖jet w (f ν) x‖ :=
    Finset.single_le_sum (f := fun w => ‖jet w (f ν) x‖) (fun _ _ => norm_nonneg _) hmem
  have h2 : (∑ w ∈ I, ‖jet w (f ν) x‖) ≤ B x :=
    Finset.single_le_sum (f := fun ν => ∑ w ∈ I, ‖jet w (f ν) x‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ ν)
  exact h1.trans (h2.trans ((le_abs_self _).trans ((hC x hx).trans (le_max_right _ _))))

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_clock_uniform
