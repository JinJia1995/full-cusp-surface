import MHDFourCusp.PressureValueIntegral
import RayEmbedding
import Localize

/-!
# Interior boxes on a pressure slice

Infinite differentiability at each point of a closed set need not
give a common open neighborhood of infinite differentiability. We use
a translated half-size box strictly inside the given cell. Its shape
is fixed, so the embedding constant is independent of the point.
Continuity then gives the same estimate on the faces.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Box Space event)
open scoped ContDiff

def axis : Index → Space
  | none => 0
  | some i => Pi.single i 1

variable {b : Box} {t : ℝ} {z : Space} {f : Point → Q}

/-- Spatial restriction of the word, allowing time directions in the
function already differentiated, but none in the added suffix. -/
theorem spatial_word (hf : ContDiffAt ℝ ∞ f (event t z)) (α : Word) (ht : none ∉ α) :
    Chain.mixed axis α (f ∘ event t) z = jet α f (event t z) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    cases i with
    | none => simp at ht
    | some i =>
      have hd (y : Space) : HasFDerivAt (event t) (Cartesian.spatial 2) y :=
        (Cartesian.spatial 2).hasFDerivAt.const_add _
      have he : Chain.directional axis (some i) (f ∘ event t) =ᶠ[𝓝 z]
          step (some i) f ∘ event t := by
        filter_upwards [(hd z).continuousAt.tendsto.eventually
          ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))] with y hy
        unfold step Chain.directional
        rw [fderiv_comp y (hy.differentiableAt le_rfl) (hd y).differentiableAt,
          (hd y).fderiv,ContinuousLinearMap.comp_apply,axis,Cartesian.spatial_single]
        rfl
      rw [Chain.mixed_cons,(Germ.mixed_eventuallyEq axis α he).self_of_nhds,jet_cons]
      exact ih (step_smooth hf _) (fun hi => ht (List.mem_cons_of_mem _ hi))

def inside (b : Box) : Set Space :=
  Set.pi univ (fun i => Ioo (b.lo i) (b.hi i))

def mid (b : Box) : Space := fun i => (b.lo i + b.hi i)/2

def offset (b : Box) (z : Space) : Space := fun i => (z i - b.lo i)/2

theorem inside_open (b : Box) : IsOpen (inside b) :=
  isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

theorem inside_subset (b : Box) : inside b ⊆ Icc b.lo b.hi :=
  fun _ hx => ⟨fun i => (hx i (mem_univ _)).1.le,fun i => (hx i (mem_univ _)).2.le⟩

theorem sides (hw : b.lo 0 < b.hi 0) (i : Fin 3) : b.lo i < b.hi i := by
  cases i using Fin.cases with
  | zero => exact hw
  | succ i => exact b.period i

theorem inside_closure (hw : b.lo 0 < b.hi 0) : Icc b.lo b.hi ⊆ closure (inside b) := by
  rw [inside,closure_pi_set]
  intro y hy i _
  change y i ∈ closure (Ioo (b.lo i) (b.hi i))
  rw [closure_Ioo (sides hw i).ne]
  exact ⟨hy.1 i,hy.2 i⟩

theorem mid_sides (hw : b.lo 0 < b.hi 0) (i : Fin 3) : b.lo i < mid b i := by
  unfold mid
  linarith only [sides hw i]

theorem offset_mem (hz : z ∈ inside b) : z - offset b z ∈ Icc b.lo (mid b) := by
  constructor <;> intro i <;> simp only [Pi.sub_apply,offset,mid] <;>
    linarith only [(hz i (mem_univ _)).1,(hz i (mem_univ _)).2]

theorem offset_sub (hz : z ∈ inside b) :
    (fun y => offset b z + y) '' Icc b.lo (mid b) ⊆ inside b := by
  rintro _ ⟨y,hy,rfl⟩ i _
  have ha := hy.2 i
  unfold mid at ha
  simp only [Pi.add_apply,offset,mem_Ioo]
  constructor <;> linarith only [(hz i (mem_univ _)).1,(hz i (mem_univ _)).2,hy.1 i,ha]

theorem smooth_inside (hf : ∀ y ∈ Icc b.lo b.hi, ContDiffAt ℝ ∞ f (event t y)) :
    ContDiffOn ℝ ∞ (f ∘ event t) (inside b) := by
  have he : ContDiff ℝ ∞ (event t) := contDiff_const.add (Cartesian.spatial 2).contDiff
  exact fun y hy => ((hf y (inside_subset b hy)).comp y he.contDiffAt).contDiffWithinAt

theorem extend (hf : ∀ y ∈ Icc b.lo b.hi, ContDiffAt ℝ ∞ f (event t y))
    (hz : z ∈ inside b) :
    ∃ F : Space → Q, ContDiff ℝ ∞ F ∧
      ∀ y ∈ Icc b.lo (mid b), F =ᶠ[𝓝 (offset b z + y)] f ∘ event t := by
  obtain ⟨F,hF,he⟩ := Localize.extend (isCompact_Icc.image
    (continuous_const.add continuous_id)) (inside_open b) (offset_sub hz) (smooth_inside hf)
  exact ⟨F,hF,fun y hy => he _ ⟨y,hy,rfl⟩⟩

theorem shift_integral (hz : z ∈ inside b) (g : Space → ℝ)
    (hi : IntegrableOn g (Icc b.lo b.hi)) (hg : ∀ y, 0 ≤ g y) :
    (∫ y, g (offset b z + y.val) ∂Cell.cellVolume b.lo (mid b)) ≤
      ∫ y in Icc b.lo b.hi, g y := by
  have ht := (measurePreserving_add_left volume (offset b z)).setIntegral_image_emb
    (MeasurableEquiv.addLeft (offset b z)).measurableEmbedding g (Icc b.lo (mid b))
  unfold Cell.cellVolume
  rw [integral_subtype_comap measurableSet_Icc (fun y => g (offset b z + y)), ← ht]
  exact setIntegral_mono_set hi (ae_of_all _ hg)
    ((offset_sub hz).trans (inside_subset b)).eventuallyLE

end MHDFourCusp.MHD.PressureWord.Sobolev
end
