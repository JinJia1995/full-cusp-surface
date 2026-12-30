import MHDFourCusp.GeneralJetIntegral
import MHDFourCusp.GeneralCoefficients
import MHDFourCusp.GeneralCompact

/-!
# Smooth coefficient maps for the full initial test

The only profile continuity used is the compact-open continuity of
its successive derivatives. All the other maps are built from the
physical rows and columns, their state derivatives and a finite time
crossing integral.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneEquations (pair speedDerivative)
open scoped ContDiff

variable {A : Type*} [TopologicalSpace A] {b : A → ℝ} {φ : A → ℝ → State} {D : ℝ}

theorem profile_jets (h : ∀ p, PlaneProfile (φ p))
    (hf : ∀ n, Continuous (jet h n)) : LabelJets φ :=
  ⟨fun p => (h p).1,jet_continuous hf⟩

theorem at_background {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b) (H : State → E)
    (h : ∀ {u}, u ∈ oblique → ContDiffAt ℝ ∞ H u) :
    Continuous fun p => H (background (b p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact (h (background_oblique (hb p))).continuousAt.comp (f := background ∘ b)
    (background_smooth.continuous.comp hc).continuousAt

theorem projection_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hf : LabelJets φ) (i : Family) :
    LabelJets fun p => projection (b p) (φ p) i :=
  (LabelJets.const (row_continuous hb hc i)).clm_apply hf

theorem initialShift_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hf : LabelJets φ) (i : Family) :
    LabelJets fun p => initialShift (b p) (φ p) i := by
  have hd := at_background hb hc (fderiv ℝ (magnetosonicRow i))
    (fun hu => (magnetosonicRow_smooth i hu).fderiv_right (m := ∞) (by simp))
  exact ((LabelJets.const hd).clm_apply hf).clm_apply hf.slope

theorem shifted_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hf : LabelJets φ) (i j : Family) :
    LabelJets fun z : A × ℝ => fun x => wave (b z.1) (φ z.1) j (ray (b z.1) i x z.2) := by
  have hd : Continuous fun z : A × ℝ => (c (b z.1) i-c (b z.1) j)*z.2 :=
    (((speed_continuous hb hc i).sub (speed_continuous hb hc j)).comp continuous_fst).mul
      continuous_snd
  simp_rw [wave_ray]
  exact ((projection_jets hb hc hf j).slope.param continuous_fst).shift hd

theorem amplitudeSource_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hf : LabelJets φ) (i : Family) :
    LabelJets fun z : A × ℝ => fun x => amplitudeSource (b z.1) (φ z.1) i x z.2 := by
  unfold amplitudeSource
  refine LabelJets.sum (H := fun j (z : A × ℝ) x =>
    ∑ k with j < k, pair i (background (b z.1)) j k *
      overlap (b z.1) (φ z.1) i j k x z.2) fun j _ => ?_
  refine LabelJets.sum (H := fun k (z : A × ℝ) x =>
    pair i (background (b z.1)) j k * overlap (b z.1) (φ z.1) i j k x z.2)
      fun k _ => ?_
  have hp := at_background hb hc (fun u => pair i u j k) (PlaneEquations.pair_smooth i j k)
  exact (LabelJets.const (hp.comp continuous_fst)).mul
    ((shifted_jets hb hc hf i j).mul (shifted_jets hb hc hf i k))

theorem V₂_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) (i : Family) :
    LabelJets fun p => V₂ (b p) (φ p) i := by
  let d := max D 0
  have hd : 0 ≤ d := le_max_right _ _
  have hs' (p : A) (x : ℝ) (hx : d < |x|) : φ p x = 0 :=
    hs p x ((le_max_left _ _).trans_lt hx)
  have he (p : A) : V₂ (b p) (φ p) i = fun x =>
      initialShift (b p) (φ p) i x +
        (∫ s in (0:ℝ)..(8*d/3), amplitudeSource (b p) (φ p) i x s) :=
    funext fun x => (amplitude_integral (hb p) (h p) hd (hs' p) i x le_rfl).symm
  simp_rw [he]
  have hj := profile_jets h hf
  exact (initialShift_jets hb hc hj i).add
    ((amplitudeSource_jets hb hc hj i).integral (show 0 ≤ 8*d/3 by positivity))

theorem B_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hf : LabelJets φ) (i : Family) :
    LabelJets fun p => B (b p) (φ p) i := by
  unfold B
  refine LabelJets.neg (LabelJets.sum (H := fun j (p : A) x =>
    speedDerivative i (background (b p)) j / (c (b p) i-c (b p) j) *
      projection (b p) (φ p) j x) fun j hj => ?_)
  have hd := at_background hb hc (fun u => speedDerivative i u j)
    (PlaneEquations.speedDerivative_smooth i j)
  have hne (p : A) : c (b p) i-c (b p) j ≠ 0 := sub_ne_zero.mpr
    ((eigenvalue_injective (background_oblique (hb p))).ne (Finset.mem_erase.mp hj).1.symm)
  have hs := hd.div ((speed_continuous hb hc i).sub (speed_continuous hb hc j)) hne
  exact (LabelJets.const hs).mul (projection_jets hb hc hf j)

theorem Q_jets (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) (i : Family) :
    LabelJets fun p => Q (b p) (φ p) i := by
  have hg : ∀ {u}, u ∈ oblique → ContDiffAt ℝ ∞ (genuine i) u :=
    PlaneEquations.speedDerivative_smooth i i
  have hd := at_background hb hc (fun u => fderiv ℝ (genuine i) u (column i u))
    (fun hu => ((hg hu).fderiv_right (m := ∞) (by simp)).clm_apply (column_smooth i hu))
  have hp := projection_jets hb hc (profile_jets h hf) i
  exact ((LabelJets.const (genuine_continuous hb hc i)).mul (V₂_jets hb hc h hf hs i)).add
    (((LabelJets.const hd).mul hp).mul hp.slope)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.B_jets
#print axioms MHDFourCusp.MHD.General.Q_jets
