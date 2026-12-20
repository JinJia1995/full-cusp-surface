import StrongComparison
import StrongUniform

/-!
# Spatial regularity of the physical solution

The initial order is N+1. On each bounded cell and each strict time
interval the derivatives through order N vary continuously in L². The
last derivatives are bounded and weakly continuous there. The integration
by parts identities identify them as derivatives of the same solution,
including at time zero.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory Entry SimpleWave Strip StripNorm Chain Weights
open scoped ContDiff Topology

variable {n N : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

def SobolevSlab (period : Fin n → ℝ) (N : ℕ) (U : Space n → E)
    (W : ℕ → Space n → E) (b : ℝ) : Prop :=
  ∃ (V : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (V i)),
  (∀ᶠ i in atTop, ∀ x, time n x ≤ b → V i =ᶠ[𝓝 x] W i) ∧
  ∀ a : ℝ, 0 < a →
  let lo := lower (n := n) a
  let up := upper a period
  let μ := Cell.cellVolume lo up
  ∃ J : ℝ → List (Index n) → Lp E 2 μ,
    (∀ t ∈ Icc 0 b, Reg.WeakCell e none N lo up (Axes.origin e none) (spatial n) t U (J t)) ∧
    (∀ α ∈ Cell.spatialWords (none : Index n) N, ContinuousOn (fun t => J t α) (Icc 0 b)) ∧
    (∀ α ∈ Cell.spatialWords (none : Index n) (N+1), ∀ χ : Lp E 2 μ →L[ℝ] ℝ,
      ContinuousOn (fun t => χ (J t α)) (Icc 0 b)) ∧
    (∀ α ∈ Cell.spatialWords (none : Index n) N,
      TendstoUniformlyOn (fun i t => Reg.smoothJet e lo up (Axes.origin e none)
        (spatial n) t (V i) (sm i) α) (fun t => J t α) atTop (Icc 0 b)) ∧
    (∀ α ∈ Cell.spatialWords (none : Index n) (N+1), ∀ χ : Lp E 2 μ →L[ℝ] ℝ,
      TendstoUniformlyOn (fun i t => χ (Reg.smoothJet e lo up (Axes.origin e none)
        (spatial n) t (V i) (sm i) α)) (fun t => χ (J t α)) atTop (Icc 0 b)) ∧
    ∃ C : ℝ, ∀ t ∈ Icc 0 b, ∀ α ∈ Cell.spatialWords (none : Index n) (N+1), ‖J t α‖ ≤ C

set_option maxHeartbeats 1800000 in
omit [FiniteDimensional ℝ E] in
theorem cell_jet_bound (N : ℕ) (lo up : Point n) (b : ℝ)
    (V : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (V i))
    (top : ∃ G : ℝ, 0 < G ∧ ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      Reg.mass e none N lo up (Axes.origin e none) (spatial n) (V i) (V j) t ≤ G) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Icc 0 b, ∀ α ∈ Cell.spatialWords (none : Index n) (N+1),
      ‖Reg.smoothJet e lo up (Axes.origin e none) (spatial n) t (V i) (sm i) α‖ ≤ C := by
  obtain ⟨G,hG,k,hk⟩ := top
  let W := Cell.spatialWords (none : Index n) (N+1)
  let X := fun i t => Reg.smoothJet e lo up (Axes.origin e none) (spatial n) t (V i) (sm i)
  have ho : Continuous (Axes.origin e (none : Index n)) :=
    continuous_id.smul continuous_const
  have cont : Continuous (fun t => ∑ α ∈ W, ‖X k t α‖) :=
    continuous_finset_sum _ fun α _ =>
      (Reg.smoothJet_continuous e lo up _ (spatial n) ho (V k) (sm k) α).norm
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := 0) (b := b)).bddAbove_image cont.continuousOn
  refine ⟨Real.sqrt G + D,?_⟩
  filter_upwards [eventually_ge_atTop k] with i hi
  intro t ht α hα
  have diff : (∑ β ∈ W, ‖X i t β - X k t β‖^2) ≤ G :=
    (Reg.mass_eq_jet_sum e none N lo up _ (spatial n) t _ _ (sm i) (sm k)).symm.le.trans
      (hk i hi k le_rfl t ht)
  have small : ‖X i t α - X k t α‖^2 ≤ G :=
    (Finset.single_le_sum (f := fun β => ‖X i t β - X k t β‖^2)
      (fun _ _ => sq_nonneg _) hα).trans diff
  have base : ‖X k t α‖ ≤ D :=
    (Finset.single_le_sum (f := fun β => ‖X k t β‖) (fun _ _ => norm_nonneg _) hα).trans
      (hD ⟨t,ht,rfl⟩)
  exact (sub_le_iff_le_add.mp (norm_sub_norm_le (X i t α) (X k t α))).trans
    (add_le_add (le_of_sq_le_sq (small.trans_eq (Real.sq_sqrt hG.le).symm)
      (Real.sqrt_nonneg G)) base)

set_option maxHeartbeats 3800000 in
theorem sobolev_slab (hr : 0 < R) (hp : ∀ i, 0 < period i) (hN : 1 ≤ N)
    (b : ℝ) (V : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (V i))
    (cau : CylinderCauchy hr period hp (N-1) V b)
    (top : ∀ a : ℝ, 0 < a → ∃ G : ℝ, 0 < G ∧ ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) t ≤ G)
    (U : Space n → E) (W : ℕ → Space n → E)
    (same : ∀ᶠ i in atTop, ∀ x, time n x ≤ b → V i =ᶠ[𝓝 x] W i)
    (point : ∀ x, time n x ∈ Icc 0 b → Tendsto (fun i => V i x) atTop (𝓝 (U x))) :
    SobolevSlab period N U W b := by
  refine ⟨V,sm,same,?_⟩
  intro a ha lo up μ
  have sides : lo ≤ up := by
    intro i
    cases i using Fin.cases with
    | zero => exact (neg_lt_self ha).le
    | succ j => exact (hp j).le
  have ho : Continuous (Axes.origin e (none : Index n)) := continuous_id.smul continuous_const
  have localMass : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      Reg.mass e none (N-1) lo up (Axes.origin e none) (spatial n) (V i) (V j) t ≤ ε := by
    intro ε hε
    obtain ⟨k,hk⟩ := cau ε hε
    refine ⟨k,?_⟩
    intro i hi j hj t ht
    obtain ⟨finite,small⟩ := hk i hi j hj t ht
    exact (slab_mass_le hr period hp a le_rfl (sm i) (sm j) finite).trans small
  obtain ⟨J,weak,conv⟩ := Reg.uniform_weak_cell e none (N-1) lo up (Axes.origin e none)
    (spatial n) ho b V sm localMass U (fun t ht z => point _ (by
      simpa only [Reg.liftCell,show ∀ z : Point n,
        time n (Axes.origin e none t + spatial n z) = t from fun z => by
          simp [time,Axes.origin,e]] using ht)) sides
  rw [Nat.sub_add_cancel hN] at conv
  obtain ⟨C,est⟩ := cell_jet_bound N lo up b V sm (top a ha)
  have complete (t : ℝ) (ht : t ∈ Icc 0 b) :=
    Reg.complete_weak_cell e none N lo up (Axes.origin e none) (spatial n) t V sm sides
      U (J t) hN (weak t ht) (fun α hα => (conv α hα).2.tendsto_at ht)
      (B := C) (est.mono fun _ hi => hi t ht)
  choose! K rows agree bounded closed using complete
  have lowerCont (α) (hα : α ∈ Cell.spatialWords (none : Index n) N) :
      ContinuousOn (fun t => K t α) (Icc 0 b) :=
    (conv α hα).1.congr (fun t ht => agree t ht α hα)
  have lowerLimit (α) (hα : α ∈ Cell.spatialWords (none : Index n) N) :
      TendstoUniformlyOn (fun i t => Reg.smoothJet e lo up (Axes.origin e none)
        (spatial n) t (V i) (sm i) α) (fun t => K t α) atTop (Icc 0 b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (conv α hα).2 ε hε] with i hi
    intro t ht
    rw [agree t ht α hα]
    exact hi t ht
  exact ⟨K,rows,lowerCont,strong_continuity N lo up b K (fun t ht => (rows t ht).2)
    lowerCont bounded closed,lowerLimit,strong_uniform N lo up b sides V sm K
    (fun t ht => (rows t ht).2) lowerLimit bounded closed est,C,bounded⟩

end Cusp.Cartesian
