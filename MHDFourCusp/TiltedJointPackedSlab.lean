import MHDFourCusp.TiltedJointLast

/-!
# The slab of the actual time jet

Compact extension is used only to give the minimum lemma continuous
representatives. Neither a PDE solution nor a positive minimum is
extended. The first jet and the minimum are read off the given field.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Cusp.Chain Set Filter Topology
open MaterialShrink (samples path_deriv)
open scoped ContDiff

variable {X D κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {a b : Strip.Point 2} {L : Strip.Point 2 →L[ℝ] D} {e : κ → D} {t : κ}
  {f : D → Frame.Q (Fin 2) X} {s₀ u : ℝ}

def spacingJet (a b : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D) (e : κ → D)
    (t : κ) (f : D → Frame.Q (Fin 2) X) (β : List κ) (s : ℝ) (z : Icc a b) :=
  (samples a b L e t f β s z).2.1.1

def packedMin (a b : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D) (e : κ → D)
    (t : κ) (f : D → Frame.Q (Fin 2) X) (s : ℝ) :=
  sInf (range (spacingJet a b L e t f [] s))

theorem spacingJet_deriv {s : ℝ} {y : Icc a b}
    (h : ∃ g : D → Frame.Q (Fin 2) X, ContDiff ℝ ∞ g ∧
      g =ᶠ[𝓝 (s • e t + L y.val)] f) :
    HasDerivAt (fun v => spacingJet a b L e t f [] v y) (spacingJet a b L e t f [t] s y) s := by
  have hd := path_deriv e t [] f (ContinuousLinearMap.id ℝ _) (L y.val) s h
  exact hd.snd.fst.fst

variable [FiniteDimensional ℝ D]

theorem packed_slab (hab : a ≤ b)
    (near : ∀ s ∈ Icc s₀ u, ∀ y : Icc a b,
      ∀ᶠ x in 𝓝 (s • e t + L y.val), ContDiffAt ℝ ∞ f x) :
    ∃ J V : ℝ → Icc a b → ℝ,
      Spacing.Slab J V (packedMin a b L e t f) s₀ u ∧
      ∀ s ∈ Icc s₀ u, ∀ y, J s y = spacingJet a b L e t f [] s y ∧
        V s y = spacingJet a b L e t f [t] s y := by
  let φ : Icc s₀ u × Icc a b → D := fun p => p.1.val • e t + L p.2.val
  have hφ : Continuous φ := (continuous_fst.subtype_val.smul continuous_const).add
    (L.continuous.comp continuous_snd.subtype_val)
  let U := interior {x | ContDiffAt ℝ ∞ f x}
  have sub : range φ ⊆ U := by
    rintro _ ⟨p,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (near p.1 p.1.property p.2)
  have hf : ContDiffOn ℝ ∞ f U := fun x hx =>
    (show ContDiffAt ℝ ∞ f x from interior_subset hx).contDiffWithinAt
  obtain ⟨g,hg,eq⟩ := Extension.extension_given_cutoff
    ⟨Real.smoothTransition,Real.smoothTransition.contDiff,
      fun _ => Real.smoothTransition.zero_of_nonpos,fun _ => Real.smoothTransition.one_of_one_le⟩
    (isCompact_range hφ) isOpen_interior sub hf
  have same (s) (hs : s ∈ Icc s₀ u) (y : Icc a b) (β : List κ) :
      spacingJet a b L e t g β s y = spacingJet a b L e t f β s y :=
    congrArg (fun w : Frame.Q (Fin 2) X => w.2.1.1)
      (Germ.mixed_eventuallyEq e β (eq _ ⟨(⟨s,hs⟩,y),rfl⟩)).self_of_nhds
  have cont (β : List κ) :
      Continuous (fun p : ℝ × Icc a b => spacingJet a b L e t g β p.1 p.2) :=
    ((Composition.smooth e β hg).continuous.comp
      ((continuous_fst.smul continuous_const).add
        (L.continuous.comp continuous_snd.subtype_val))).snd.fst.fst
  refine ⟨spacingJet a b L e t g [],spacingJet a b L e t g [t],
    ⟨cont [],cont [t],fun _ _ _ => spacingJet_deriv ⟨g,hg,EventuallyEq.rfl⟩,?_⟩,
    fun s hs y => ⟨same s hs y [],same s hs y [t]⟩⟩
  intro s hs
  letI : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hab⟩⟩
  have h : Continuous (spacingJet a b L e t g [] s) := (cont []).comp
    (continuous_const.prodMk continuous_id)
  unfold packedMin
  rw [← show spacingJet a b L e t g [] s = spacingJet a b L e t f [] s from
    funext fun y => same s hs y []]
  exact (isCompact_range h).isLeast_sInf (range_nonempty _)

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
