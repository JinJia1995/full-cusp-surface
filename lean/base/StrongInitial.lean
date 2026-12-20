import CartesianAxes
import CellReverse
import InitialUniform
import PeriodicBox

/-!
# Initial comparison at the full spatial order

The initial jets are prescribed on a box whose transverse intervals can
start anywhere. The comparison cones use transverse intervals starting
at zero and can have arbitrarily large bases. Periodicity moves the
transverse intervals. Beyond the longitudinal faces the two traces agree
on an open part of the initial slice, so each spatial derivative of their
difference vanishes there. Consequently the bound for the original box
holds on every cone base with the same constant and derivative order.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory Strip SimpleWave StripNorm Entry Chain
open scoped ContDiff Topology

variable {n k N : ℕ} {R L P D₀ : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 1800000 in
theorem initial_mass_compare (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (lo up : Point n) (width : ∀ i : Fin n, up i.succ - lo i.succ = period i)
    (left : lo 0 < P-D₀) (right : P+D₀ < up 0)
    {u v : Space n → E} (su : ContDiff ℝ ∞ u) (sv : ContDiff ℝ ∞ v)
    (pu : ∀ j, Function.Periodic u ((axes hr period hp).period j))
    (pv : ∀ j, Function.Periodic v ((axes hr period hp).period j))
    (same : ∀ x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → u x = v x)
    (N : ℕ) (a : ℝ) :
    Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n) u v 0 ≤
      Reg.mass e none N lo up (Axes.origin e none) (spatial n) u v 0 := by
  let g := fun z => spatialDensity e none N u v (spatial n z)
  have cont : Continuous g := (Reg.spatial_cont e none N su sv).comp (spatial n).continuous
  have per (j : Fin n) :
      ∀ᵐ z ∂volume, g (z + period j • (Pi.single j.succ 1 : Point n)) = g z := by
    refine ae_of_all _ fun z => ?_
    unfold g
    rw [map_add,map_smul,spatial_single,← axes_period hr period hp j]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [Reg.level_periodic_word (pu j),Reg.level_periodic_word (pv j)]
  let B := Icc (lower a : Point n) (upper a period)
  let Q := Icc (Fin.cases (lo 0) (fun _ => 0) : Point n) (Fin.cases (up 0) period)
  have vanish (z : Point n) (hz : z ∈ B \ (B ∩ Q)) : g z = 0 := by
    have far : D₀ < |z 0-P| := by
      by_contra! near
      obtain ⟨h₁,h₂⟩ := abs_le.mp near
      apply hz.2
      refine ⟨hz.1,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact (show lo 0 ≤ z 0 by linarith only [left,h₁])
        | succ j => exact hz.1.1 j.succ
      · intro i
        cases i using Fin.cases with
        | zero => exact (show z 0 ≤ up 0 by linarith only [right,h₂])
        | succ j => exact hz.1.2 j.succ
    refine Finset.sum_eq_zero ?_
    intro α hα
    have eq := Reg.initial_exterior (axes hr period hp) su sv same α
      (Cell.mem_spatialWords.mp hα).2 (spatial n z) rfl far
    simp only [eq,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have trim : (∫ z in B, g z) = ∫ z in B ∩ Q, g z :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc inter_subset_left vanish
  have sub : B ∩ Q ⊆ Q := inter_subset_right
  unfold Reg.mass Cell.cellVolume
  simp only [Axes.origin,zero_smul,zero_add]
  rw [integral_subtype_comap measurableSet_Icc g,integral_subtype_comap measurableSet_Icc g,
    transverse_integral hp lo up width g cont.locallyIntegrable per]
  refine trim.le.trans ?_
  exact setIntegral_mono_set cont.integrableOn_Icc
    (ae_of_all _ fun z => spatialDensity_nonneg e none N u v (spatial n z)) sub.eventuallyLE

variable {base : Space n → E}

set_option maxHeartbeats 1800000 in
/-- Equality of the initial traces suffices. The extension away from the
initial slice does not enter any of the spatial derivatives. -/
theorem strong_initial (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (pre : Reg.Region e none (Axes.origin e none) (spatial n) E k N L)
    (widths : ∀ i, i ≠ 0 → pre.up i-pre.lo i = upper R period i-lower R i)
    (left : pre.lo 0 < P-D₀) (right : P+D₀ < pre.up 0)
    (fᵢ : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (out : ∀ i x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → fᵢ i x = base x)
    (per : ∀ i j, Function.Periodic (fᵢ i) ((axes hr period hp).period j))
    (J : List (Index n) → Lp E 2 (Cell.cellVolume pre.lo pre.up))
    (jets : ∀ β ∈ Cell.spatialWords (none : Index n) (N+1), Tendsto (fun i =>
      Reg.smoothJet e pre.lo pre.up (Axes.origin e none) (spatial n) 0 (fᵢ i) (sm i) β)
      atTop (𝓝 (J β)))
    (V : ℕ → Space n → E) (smooth : ∀ i, ContDiff ℝ ∞ (V i))
    (trace : ∀ᶠ i in atTop, ∀ x, time n x = 0 → V i x = fᵢ i x) :
    ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ h : ℕ, ∀ i ≥ h, ∀ j ≥ h,
      Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) 0 ≤ ε := by
  have width (j : Fin n) : pre.up j.succ - pre.lo j.succ = period j := by
    rw [widths j.succ j.succ_ne_zero]
    exact sub_zero _
  obtain ⟨m,hm⟩ := eventually_atTop.mp trace
  have words (i : ℕ) (hi : m ≤ i) :=
    slice_trace_words (axes hr period hp) (hm i hi) (fun _ _ => (sm i).contDiffAt)
      (fun _ _ => (smooth i).contDiffAt)
  intro a _ ε hε
  obtain ⟨h,small⟩ := Reg.mass_cauchy_of_jets e none N pre.lo pre.up
    (Axes.origin e none) (spatial n) 0 fᵢ sm J jets ε hε
  refine ⟨max m h,?_⟩
  intro i hi j hj
  obtain ⟨mi,hi'⟩ := max_le_iff.mp hi
  obtain ⟨mj,hj'⟩ := max_le_iff.mp hj
  have same (x : Space n) (hx : time n x = 0) (far : D₀ ≤ |longitudinal n x-P|) :
      fᵢ i x = fᵢ j x := (out i x hx far).trans (out j x hx far).symm
  have bound := initial_mass_compare hr hp pre.lo pre.up width left right
    (sm i) (sm j) (per i) (per j) same N a
  refine le_trans ?_ (bound.trans (small i hi' j hj'))
  apply le_of_eq
  unfold Reg.mass
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  refine Finset.sum_congr rfl ?_
  intro α hα
  have ht := (Cell.mem_spatialWords.mp hα).2
  have zero : time n (Axes.origin e none 0 + spatial n z.val) = 0 := by
    simpa only [Axes.origin,zero_smul,zero_add] using (show time n (spatial n z.val) = 0 from rfl)
  rw [words i mi α ht _ zero,words j mj α ht _ zero]

end Cusp.Cartesian
