import MHDFourCusp.TiltedRestart
import MHDFourCusp.CylinderSobolev
import SlabVolume
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The spatial norm for the graph restart

The native measure contains an extra label in the compact cell. Its
projection is ordinary volume on the cylinder. The squared norm of a
derivative of the augmented trace then splits into the physical trace
and the same derivative of the graph slope.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphStep
open Cusp FullShear PressureEnergy CartesianEnergy Set MeasureTheory Filter Topology
open Cauchy.Native (ax period pos)
open Cartesian (joinSpace cylinderIndex transverseVolume spaceProj e)
open scoped ContDiff

abbrev Label := ℝ × Icc (Cartesian.lower 1) (Cartesian.upper 1 period)

def view (z : Label) : Space := spaceProj 2 (ax.cylinder 0 z)

theorem view_preserving :
    MeasurePreserving view Cauchy.Native.volume (volume.restrict cylinder) := by
  have ht : MeasurePreserving (Subtype.val : Icc (0 : Fin 2 → ℝ) period → (Fin 2 → ℝ))
      (transverseVolume period) (volume.restrict (Icc 0 period)) := by
    refine ⟨measurable_subtype_coe,?_⟩
    unfold Cartesian.transverseVolume
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,Subtype.range_coe]
  have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod ht
  have hj : MeasurePreserving (joinSpace 2) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (2+1) => ℝ) 0).symm _
  have pre : joinSpace 2 ⁻¹' cylinder = (univ : Set ℝ) ×ˢ Icc 0 period := by
    ext z
    constructor
    · intro hz
      exact ⟨mem_univ _,fun i => by simpa only [Cartesian.joinSpace_succ] using (hz i).1,
        fun i => by simpa only [Cartesian.joinSpace_succ] using (hz i).2⟩
    · rintro ⟨_,lo,hi⟩ i
      rw [Cartesian.joinSpace_succ]
      exact ⟨lo i,hi i⟩
  have jr := hj.restrict_preimage measurable_cylinder
  rw [pre,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ] at jr
  have eq : view ∘ cylinderIndex zero_lt_one period =
      (joinSpace 2) ∘ Prod.map id (Subtype.val : Icc (0 : Fin 2 → ℝ) period → _) := by
    funext z
    simp only [Function.comp_apply,view,Cauchy.Native.ax,Prod.map_apply,id_eq]
    rw [← Cartesian.joinSpace_cylinder]
    simp only [SimpleWave.Axes.origin, zero_smul, zero_add,Cartesian.spaceProj_spatial]
    rfl
  have hm : Measurable view :=
    (spaceProj 2).continuous.measurable.comp
      (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hm,?_⟩
  unfold Cauchy.Native.volume Cartesian.cylinderVolume
  rw [Measure.map_map hm (Cartesian.cylinderIndex_continuous _ _).measurable,eq]
  exact (jr.comp hp).map_eq

theorem native_integral {f : Space → ℝ} (hf : IntegrableOn f cylinder) :
    Integrable (f ∘ view) Cauchy.Native.volume ∧
    (∫ z, f (view z) ∂Cauchy.Native.volume) = ∫ z in cylinder, f z := by
  have hm := (show Integrable f (volume.restrict cylinder) from hf).aestronglyMeasurable
  refine ⟨(view_preserving.integrable_comp hm).mpr hf,?_⟩
  rw [← view_preserving.map_eq] at hm ⊢
  exact (integral_map view_preserving.measurable.aemeasurable hm).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each ordered derivative up to and including order six is measured
on one transverse period and the whole longitudinal line. -/
def Six (g : Space → E) (M : ℝ) :=
  ∀ α : List (Fin 3), α.length ≤ 6 →
    IntegrableOn (fun x => ‖Chain.mixed spatialAxis α g x‖^2) cylinder ∧
      (∫ x in cylinder, ‖Chain.mixed spatialAxis α g x‖^2) ≤ M

def budget (M : ℝ) :=
  ((Cell.spatialWords (none : Cartesian.Index 2) 6).card : ℝ) * M

theorem budget_nonneg {M : ℝ} (h : 0 ≤ M) : 0 ≤ budget M :=
  mul_nonneg (Nat.cast_nonneg _) h

private theorem density_of_words {g : Space → E} {b : E} {M : ℝ} (N : ℕ)
    (hg : ContDiff ℝ ∞ g)
    (hm : ∀ α : List (Fin 3), α.length ≤ N+1 →
      IntegrableOn (fun x => ‖Chain.mixed spatialAxis α (g - fun _ => b) x‖^2) cylinder ∧
        (∫ x in cylinder, ‖Chain.mixed spatialAxis α (g - fun _ => b) x‖^2) ≤ M) :
    let f := fun z => Entry.spatialDensity e none N (Cartesian.lift g) (fun _ => b)
      (ax.cylinder 0 z)
    Integrable f Cauchy.Native.volume ∧ (∫ z, f z ∂Cauchy.Native.volume) ≤
      ((Cell.spatialWords (none : Cartesian.Index 2) (N+1)).card : ℝ) * M := by
  let W := Cell.spatialWords (none : Cartesian.Index 2) (N+1)
  let v (β : List (Cartesian.Index 2)) (z : Label) :=
    ‖Chain.mixed e β (Cartesian.lift g) (ax.cylinder 0 z) -
      Chain.mixed e β (fun _ : Point => b) (ax.cylinder 0 z)‖^2
  have hv (β) (hb : β ∈ W) :
      Integrable (v β) Cauchy.Native.volume ∧ (∫ z, v β z ∂Cauchy.Native.volume) ≤ M := by
    obtain ⟨α,hα,rfl⟩ := Cartesian.spatial_letters (N+1) β hb
    obtain ⟨hi,hb⟩ := hm α hα
    have eq : v (α.map some) =
        (fun x => ‖Chain.mixed spatialAxis α (g - fun _ => b) x‖^2) ∘ view := by
      funext z
      change ‖Chain.mixed e (α.map some) (Cartesian.lift g) (ax.cylinder 0 z) -
        Chain.mixed e (α.map some) (Cartesian.lift (fun _ => b)) (ax.cylinder 0 z)‖^2 = _
      rw [Cartesian.mixed_lift hg,Cartesian.mixed_lift contDiff_const]
      simp only [Function.comp_apply,Chain.mixed_sub _ _ hg contDiff_const]
      rfl
    rw [eq]
    exact ⟨(native_integral hi).1,(native_integral hi).2.trans_le hb⟩
  have hi := fun i hi => (hv i hi).1
  refine ⟨?_,?_⟩
  · change Integrable (fun z => ∑ i ∈ W, v i z) Cauchy.Native.volume
    exact integrable_finset_sum W hi
  change (∫ z, ∑ i ∈ W, v i z ∂Cauchy.Native.volume) ≤ (W.card : ℝ) * M
  rw [integral_finset_sum W hi,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  exact fun i h => (hv i h).2

theorem slice_of_six {g : Space → E} {H : Set E} {b : E} {M : ℝ}
    (hg : ContDiff ℝ ∞ g) (hH : ∀ z, g z ∈ H) (hm : Six (g - fun _ => b) M) :
    StripNorm.SliceBound ax Cauchy.Native.volume (fun _ => b) H (Cartesian.lift g) 0
      (budget M) :=
  ⟨fun _ => hH _, density_of_words (b := b) (M := M) 5 hg hm⟩

end MHDFourCusp.MHD.GraphStep
