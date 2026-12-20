import SlabCone

/-!
# A continuous initial trace for the cone energy

The physical equation need only hold at positive times. We integrate
from an interior time δ, keeping the cone and its cutoff fixed. On the
closed parameter cylinder continuity of the density then allows δ to
decrease to the initial time. No trace of the flux is needed there.
-/

namespace Cusp.Reg.Cone
open Chain Filter Set MeasureTheory Strip
open scoped Topology

variable {D : Type*} {κ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {n : ℕ} {lo up : Point n} {k : Fin (n+1)}
  {e : κ → D} {t : κ} {σ : Fin (n+1) → κ}
  {a b : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  (d : Cone lo up e t σ o L k a b)
  {Y : D → ℝ} {P : Fin (n+1) → D → ℝ} {H : ℝ}

/-- The lower limit of integration may change while the left and
right edges are measured from the original time a. -/
theorem late_growth {h δ : ℝ} (hδ : δ ∈ Icc a h) (hH : 0 ≤ H)
    (regular : ∀ τ ∈ Icc δ h, ∀ z ∈ Icc (d.left τ) (d.right τ),
      let x := o τ + L z
      ContDiffAt ℝ 1 Y x ∧ (∀ j, ContDiffAt ℝ 1 (P j) x) ∧ |P k x| ≤ d.ν * Y x ∧
      directional e t Y x + (∑ j, directional e (σ j) (P j) x) ≤ H * Y x)
    (positive : ∀ τ ∈ Icc δ h, ∀ z ∈ Icc (d.left τ) (d.right τ), 0 ≤ Y (o τ + L z))
    (period : ∀ τ ∈ Icc δ h, ∀ j, j ≠ k → ∀ z w, StripNorm.cellPair lo up j z w →
      P j (liftCell lo up o L τ z) = P j (liftCell lo up o L τ w))
    (m : ℕ) :
    (∫ z, (d.cut m * Y) (liftCell lo up o L h z) ∂Cell.cellVolume lo up) ≤
      Real.exp (H * (h-δ)) *
        ∫ z, (d.cut m * Y) (liftCell lo up o L δ z) ∂Cell.cellVolume lo up := by
  let X := liftCell lo up o L
  have hY (τ) (hτ : τ ∈ Icc δ h) (z) : ContDiffAt ℝ 1 (d.cut m * Y) (X τ z) :=
    d.cut_smooth m z.property fun hz => (regular τ hτ z.val hz).1
  have hP (τ) (hτ : τ ∈ Icc δ h) (j z) : ContDiffAt ℝ 1 (d.cut m * P j) (X τ z) :=
    d.cut_smooth m z.property fun hz => (regular τ hτ z.val hz).2.1 j
  refine energy_integral (e := e) (t := t) (σ := σ) (F := fun j => d.cut m * P j)
    hY hP d.cell.chart (fun τ _ z => (d.cell.time τ).add_const (L z.val)) ?_ ?_ hH ?_
    h ⟨hδ.2,le_rfl⟩
  · intro τ hτ
    have ht := Ico_subset_Icc_self hτ
    exact flux_zero (o := o τ) (L := L) (fun j => (d.cell.widths j).le)
      (fun _ => rfl) d.cell.normal (hP τ ht) (d.cut_faces m (hδ.1.trans hτ.1) (period τ ht))
  · intro τ hτ z
    exact d.cut_bound m z.property (regular τ (Ico_subset_Icc_self hτ) z.val)
  · intro τ hτ z
    by_cases hz : z.val ∈ Icc (d.left τ) (d.right τ)
    · exact mul_nonneg (gate_nonneg d.π d.ρ a (lo k) (up k) d.ν m _) (positive τ hτ z.val hz)
    · exact le_of_eq (d.cut_current m z.property hz Y).eq_of_nhds.symm

/-- Only the density must extend continuously to the initial slice. -/
theorem continuous_growth {h : ℝ} (hh : h ∈ Ioc a b) (hH : 0 ≤ H)
    (regular : ∀ τ ∈ Ioc a h, ∀ z ∈ Icc (d.left τ) (d.right τ),
      let x := o τ + L z
      ContDiffAt ℝ 1 Y x ∧ (∀ j, ContDiffAt ℝ 1 (P j) x) ∧ |P k x| ≤ d.ν * Y x ∧
      directional e t Y x + (∑ j, directional e (σ j) (P j) x) ≤ H * Y x)
    (positive : ∀ τ ∈ Ioc a h, ∀ z ∈ Icc (d.left τ) (d.right τ), 0 ≤ Y (o τ + L z))
    (period : ∀ τ ∈ Ioc a h, ∀ j, j ≠ k → ∀ z w, StripNorm.cellPair lo up j z w →
      P j (liftCell lo up o L τ z) = P j (liftCell lo up o L τ w))
    (cont : ContinuousOn (fun p : ℝ × Icc lo up => Y (liftCell lo up o L p.1 p.2))
      (Icc a h ×ˢ univ))
    (m : ℕ) :
    (∫ z, (d.cut m * Y) (liftCell lo up o L h z) ∂Cell.cellVolume lo up) ≤
      Real.exp (H * (h-a)) *
        ∫ z, (d.cut m * Y) (liftCell lo up o L a z) ∂Cell.cellVolume lo up := by
  let X := liftCell lo up o L
  let I (r : ℝ) := ∫ z, (d.cut m * Y) (X r z) ∂Cell.cellVolume lo up
  have cI : ContinuousOn I (Icc a h) := by
    have inc : Continuous (fun q : Icc a h × Icc lo up => ((q.1 : ℝ),q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have cY := cont.comp_continuous inc (fun q => ⟨q.1.property,mem_univ _⟩)
    have cut : Continuous (d.cut m) := (gate_smooth d.π d.ρ a (lo k) (up k) d.ν m).continuous
    apply continuousOn_iff_continuous_restrict.mpr
    exact StripNorm.continuous_parametric_integral (Cell.cellVolume lo up)
      (g := fun (r : Icc a h) z => (d.cut m * Y) (X r z))
      ((cut.comp (d.cell.chart.comp inc)).mul cY)
  have right : ContinuousOn (fun r => Real.exp (H * (h-r)) * I r) (Icc a h) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).rexp.continuousOn.mul cI
  have lim := (right a (left_mem_Icc.mpr hh.1.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hh.1))
  apply ge_of_tendsto lim
  filter_upwards [Ioc_mem_nhdsGT hh.1] with δ hδ
  have inside (τ : ℝ) (hτ : τ ∈ Icc δ h) : τ ∈ Ioc a h := ⟨hδ.1.trans_le hτ.1,hτ.2⟩
  exact d.late_growth (δ := δ) (h := h) ⟨hδ.1.le,hδ.2⟩ hH
    (fun τ hτ => regular τ (inside τ hτ)) (fun τ hτ => positive τ (inside τ hτ))
    (fun τ hτ => period τ (inside τ hτ)) m

end Cusp.Reg.Cone
