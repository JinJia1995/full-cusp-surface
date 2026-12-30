import MHDFourCusp.ClockVariationProfile
import MHDFourCusp.PressureMinimum
import MHDFourCusp.CylinderExhaustion

/-!
# A clock for the spatial minimum of the spacing

The cell includes both transverse periods. A tie in the minimum
does not affect the right derivative. We extend J in time along
its initial tangent to apply the compact minimum theorem.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation
open Cusp MHD Set Filter Topology
open MHD.PressureEnergy (Box event vec)
open MHD.PressureWord.Top (level μ dJ)
open MHD.CartesianEnergy (bottom top)
open scoped ContDiff

variable {b : Box} {f : PressureRows.Chart} {s ε T δ c : ℝ}

/-- The width δ is fixed before choosing ε. The time interval begins at
the entrance and has length ε⁵⁰/8. -/
def box (ε T : ℝ) (hd : 0 < δ) : Box where
  start := T - ε^50
  stop := T - 7*ε^50/8
  lo := bottom δ
  hi := top δ
  χ := cutoff δ
  time := by linarith only [sq_nonneg (ε^25)]
  sides := CartesianEnergy.ordered hd.le
  period := by intro j; rw [CartesianEnergy.bottom_y,CartesianEnergy.top_y]; positivity
  smooth := cutoff_smooth δ
  left := by simp [cutoff]
  right := by simp [cutoff]

theorem box_shift (ε T : ℝ) (hd : 0 < δ) (j : Fin 2) :
    (box ε T hd).shift j = (2*Real.pi) • vec (.y j) := by
  simp [Box.shift,box]

/-- The same conclusions hold for any shorter closed interval and
any admissible cutoff on the same pressure cell. -/
structure Fits (ε T δ : ℝ) (b : Box) : Prop where
  start : b.start = T - ε^50
  stop : b.stop < T - 3*ε^50/4
  left : b.lo = bottom δ
  right : b.hi = top δ

theorem box_fits (he : 0 < ε) (T : ℝ) (hd : 0 < δ) : Fits ε T δ (box ε T hd) :=
  ⟨rfl,by change T - 7*ε^50/8 < _; linarith only [pow_pos he 50],rfl,rfl⟩

theorem cell_minimum (h : b.On (ContDiffAt ℝ 1 f.J)) (hs : s ∈ Icc b.start b.stop) :
    IsLeast (range (level b f s)) (μ b f s) := by
  letI : Nonempty (PressureWord.Top.Cell b) := ⟨⟨b.lo,left_mem_Icc.mpr b.sides⟩⟩
  have hc : Continuous (level b f s) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (h s hs z z.property).continuousAt.comp (f := fun z : PressureWord.Top.Cell b =>
      event s z) (Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)).continuousAt
  exact (isCompact_range hc).isLeast_sInf (range_nonempty _)

theorem cell_extension (h : b.On (ContDiffAt ℝ 1 f.J)) :
    ∃ J V : ℝ → PressureWord.Top.Cell b → ℝ,
      Spacing.Slab J V (μ b f) b.start b.stop ∧
      ∀ s ∈ Icc b.start b.stop, ∀ z, J s z = level b f s z ∧ V s z = dJ f (event s z) .t := by
  have reg : Cell.Regular b.start b.stop b.lo b.hi
      (fun t z => f.J (event t z)) (fun t z => dJ f (event t z) .t) := by
    refine ⟨Box.Joint.of_at (fun t ht z hz => (h t ht z hz).continuousAt),
      Box.Joint.of_at (fun t ht z hz =>
        (PressureEnergy.Graph.FrameC1.partial0 .t (h t ht z hz)).continuousAt),?_⟩
    intro t ht z hz
    have hj := (h t (Ico_subset_Icc_self ht) z hz).differentiableAt le_rfl
    have he : HasDerivAt (fun s => event s z) (vec .t) t := by
      simpa only [one_smul] using
        ((hasDerivAt_id' t).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
    rw [dJ,PressureEnergy.partial_eq hj]
    exact (hj.hasFDerivAt.comp_hasDerivAt t he).hasDerivWithinAt
  let e := reg.density b.time
  have eq (t : ℝ) (ht : t ∈ Icc b.start b.stop) : e.val t = level b f t := by
    funext z
    exact Cell.extend_eq (fun s => f.J (event s z)) (fun s => dJ f (event s z) .t) ht
  refine ⟨e.val,e.rate,⟨e.joint,e.speed,e.deriv,fun t ht => ?_⟩,fun t ht z =>
    ⟨congrFun (eq t ht) z,?_⟩⟩
  · rw [eq t ht]
    exact cell_minimum h ht
  change dJ f (event (Cell.clip b.start b.stop t) z) .t = _
  rw [Cell.clip_eq ht]

theorem cell_clock (h : b.On (ContDiffAt ℝ 1 f.J)) (hc : 0 < c)
    (hu : b.On (fun x => f.J x ≤ 1)) (hp : b.On (fun x => 0 < f.J x))
    (hf : b.On (fun x => c ≤ - dJ f x .t)) :
    Time.Clock (μ b f) b.start b.stop c ∧
      ∀ s ∈ Ico b.start b.stop, ∃ z : PressureWord.Top.Cell b, level b f s z = μ b f s ∧
        HasDerivWithinAt (μ b f) (dJ f (event s z) .t) (Ici s) s := by
  obtain ⟨J,V,hs,eq⟩ := cell_extension h
  refine ⟨Spacing.clock hs b.time hc ?_ ?_ ?_,fun s ht => ?_⟩
  · have ht := left_mem_Icc.mpr b.time
    have hz := left_mem_Icc.mpr b.sides
    exact ((cell_minimum h ht).2 ⟨⟨b.lo,hz⟩,rfl⟩).trans (hu _ ht _ hz)
  · intro t ht z
    rw [(eq t ht z).1]
    exact hp t ht z z.property
  · intro t ht z
    have hi := Ico_subset_Icc_self ht
    rw [(eq t hi z).2]
    exact le_neg.mpr (hf t hi z z.property)
  obtain ⟨z,hz,_,hd⟩ := Spacing.minimum_right_derivative hs ht
  obtain ⟨hj,hv⟩ := eq s (Ico_subset_Icc_self ht) z
  exact ⟨z,hj.symm.trans hz,hv ▸ hd⟩

end MHDFourCusp.Terminal.ClockVariation
end
