import RegPoint
import RegTools

/-!
# Comparison on a regular physical cell

The conditions on opposite faces apply to the undifferentiated
solutions. The boundary flux cancels for every spatial word.
The constant in the comparison does not depend on the time prefix.
-/
namespace Cusp.Reg
open Entry Chain Filter Set LocalEnergy MeasureTheory Strip
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {e : κ → D} {t : κ} {σ : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}
  {a b : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {u v : D → E}

def liftCell (lo up : Point n) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (τ : ℝ) (z : Icc lo up) := o τ + L z.val

def mass (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (u v : D → E) (τ : ℝ) :=
  ∫ z, spatialDensity e t N u v (o τ + L z.val) ∂Cell.cellVolume lo up

structure CellData (lo up : Point n) (e : κ → D) (t : κ) (σ : Fin (n+1) → κ)
    (o : ℝ → D) (L : Point n →L[ℝ] D) : Prop where
  widths : ∀ i, lo i < up i
  normal : ∀ j, L (Pi.single j 1) = e (σ j)
  time : ∀ τ, HasDerivAt o (e t) τ

namespace CellData

variable (d : CellData lo up e t σ o L)
include d

omit [DecidableEq κ] [Fintype κ] in
theorem chart : Continuous (Function.uncurry (liftCell lo up o L)) := by
  have ho : Continuous o := continuous_iff_continuousAt.mpr fun τ => (d.time τ).continuousAt
  exact (ho.comp continuous_fst).add
    (L.continuous.comp (continuous_subtype_val.comp continuous_snd))

theorem mass_cont (N : ℕ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Continuous (mass e t N lo up o L u v) :=
  Spatial.continuous_integral (Cell.cellVolume lo up) (f := fun τ z =>
    spatialDensity e t N u v (o τ + L z.val)) ((spatial_cont e t N hu hv).comp d.chart)

end CellData

namespace System

variable (s : System e t σ C B F K N)
variable (d : CellData lo up e t σ o L)

set_option maxHeartbeats 2300000 in
include d in
theorem conditional (a b : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ (u v : D → E) (h : ℝ), h ∈ Icc a b →
      (∀ τ ∈ Icc a h, ∀ z, s.At u v (liftCell lo up o L τ z)) →
      (∀ τ ∈ Icc a h, Faces (liftCell lo up o L τ) u v) →
      mass e t N lo up o L u v h ≤ G * mass e t N lo up o L u v a := by
  obtain ⟨H,hH,pt⟩ := s.local_bound
  let G := (Real.exp (H*(b-a)) * s.upper) / s.lower
  have hG : 0 ≤ G := div_nonneg (mul_nonneg (Real.exp_pos _).le s.up) s.pos.le
  refine ⟨1+G,add_pos_of_pos_of_nonneg zero_lt_one hG,?_⟩
  intro u v h hh good faces
  let X := liftCell lo up o L
  let Y := total e t N B u v
  let P := fun j => total e t N (F j) u v
  let m := Cell.cellVolume lo up
  have hY (τ) (hτ : τ ∈ Icc a h) (z) : ContDiffAt ℝ 1 Y (X τ z) := by
    have p := good τ hτ z
    exact total_smooth e t N (s.hB _ p.here) p.hu p.hv
  have hP (τ) (hτ : τ ∈ Icc a h) (j z) : ContDiffAt ℝ 1 (P j) (X τ z) := by
    have p := good τ hτ z
    exact total_smooth e t N (s.hF j _ p.here) p.hu p.hv
  have zero (τ) (hτ : τ ∈ Ico a h) :
      (∫ z, ∑ j, directional e (σ j) (P j) (X τ z) ∂m) = 0 := by
    have hτ' := Ico_subset_Icc_self hτ
    refine flux_zero (lo := lo) (up := up) (o := o τ) (L := L)
      (fun j => (d.widths j).le) (fun _ => rfl) d.normal (hP τ hτ') ?_
    intro j z w hw
    exact Finset.sum_congr rfl fun α _ => (faces τ hτ').trace e j z w hw (F j) α
  have pos (τ) (hτ : τ ∈ Icc a h) (z) : 0 ≤ Y (X τ z) :=
    (mul_nonneg s.pos.le (spatialDensity_nonneg _ _ _ _ _ _)).trans (good τ hτ z).compare.1
  have energy := energy_integral hY hP d.chart
    (fun τ _ z => (d.time τ).add_const (L z.val)) zero
    (fun τ hτ z => pt (good τ (Ico_subset_Icc_self hτ) z)) hH pos h ⟨hh.1,le_rfl⟩
  have around (τ) (hτ : τ ∈ Icc a h) :
      s.lower * mass e t N lo up o L u v τ ≤ (∫ z, Y (X τ z) ∂m) ∧
      (∫ z, Y (X τ z) ∂m) ≤ s.upper * mass e t N lo up o L u v τ := by
    have hz : Continuous (X τ) := d.chart.comp (continuous_const.prodMk continuous_id)
    have iy := Spatial.integrable_slice m (f := fun z => Y (X τ z))
      (continuous_iff_continuousAt.mpr fun z => (hY τ hτ z).continuousAt.comp
        (x := z) hz.continuousAt)
    have ig : Integrable (fun z => spatialDensity e t N u v (X τ z)) m := by
      have inn : Icc lo up := ⟨lo,le_rfl,fun j => (d.widths j).le⟩
      have p := good τ hτ inn
      exact Spatial.integrable_slice m ((spatial_cont e t N p.hu p.hv).comp hz)
    unfold mass
    rw [← integral_const_mul,← integral_const_mul]
    exact ⟨integral_mono (ig.const_mul _) iy (fun z => (good τ hτ z).compare.1),
      integral_mono iy (ig.const_mul _) (fun z => (good τ hτ z).compare.2)⟩
  have h₀ : 0 ≤ mass e t N lo up o L u v a :=
    integral_nonneg fun _ => spatialDensity_nonneg _ _ _ _ _ _
  have ex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hh.2 a) hH)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one : G ≤ 1+G) h₀)
  unfold G
  rw [div_mul_eq_mul_div,le_div_iff₀' s.pos,mul_assoc]
  exact (around h ⟨hh.1,le_rfl⟩).1.trans (energy.trans
    (mul_le_mul ex (around a ⟨le_rfl,hh.1⟩).2
      (integral_nonneg (pos a ⟨le_rfl,hh.1⟩)) (Real.exp_pos _).le))

end System

end
end Cusp.Reg
