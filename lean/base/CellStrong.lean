import RegSlab
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Strong limits of the spatial derivatives on a fixed cell

The mass is the sum of the squared L² distances for the spatial words.
Each distance is therefore controlled by the square root of the mass.
Completeness gives a limit for every word in the sum. Since the sum is
finite, the mass relative to a fixed smooth profile converges to the
sum of the squared distances of the limiting derivatives to that profile.
-/
namespace Cusp.Reg
open Filter Set Chain Strip MeasureTheory
open scoped ContDiff Topology
noncomputable section

theorem cell_norm_sq {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    {μ : Measure Z} {f : Z → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ z, ‖f z‖^2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt]
  exact integral_nonneg (fun _ => sq_nonneg _)

variable {D : Type*} {κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem cell_jet_continuous (e : κ → D) (lo up : Point n) (o : ℝ → D)
    (L : Point n →L[ℝ] D) (s : ℝ) (f : D → E) (hf : ContDiff ℝ ∞ f) (α : List κ) :
    Continuous (fun z => mixed e α f (liftCell lo up o L s z)) :=
  (Composition.smooth e α hf).continuous.comp
    (continuous_const.add (L.continuous.comp continuous_subtype_val))

theorem cell_jet_mem (e : κ → D) (lo up : Point n) (o : ℝ → D)
    (L : Point n →L[ℝ] D) (s : ℝ) (f : D → E) (hf : ContDiff ℝ ∞ f) (α : List κ) :
    MemLp (fun z => mixed e α f (liftCell lo up o L s z)) 2 (Cell.cellVolume lo up) :=
  (cell_jet_continuous e lo up o L s f hf α).memLp_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

def smoothJet (e : κ → D) (lo up : Point n) (o : ℝ → D)
    (L : Point n →L[ℝ] D) (s : ℝ) (f : D → E) (hf : ContDiff ℝ ∞ f) (α : List κ) :
    Lp E 2 (Cell.cellVolume lo up) :=
  (cell_jet_mem e lo up o L s f hf α).toLp _

theorem smoothJet_ae (e : κ → D) (lo up : Point n) (o : ℝ → D)
    (L : Point n →L[ℝ] D) (s : ℝ) (f : D → E) (hf : ContDiff ℝ ∞ f) (α : List κ) :
    ⇑(smoothJet e lo up o L s f hf α) =ᵐ[Cell.cellVolume lo up]
      fun z => mixed e α f (liftCell lo up o L s z) :=
  (cell_jet_mem e lo up o L s f hf α).coeFn_toLp

variable [Fintype κ] [DecidableEq κ]

theorem mass_eq_jet_sum (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (s : ℝ) (f g : D → E)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    mass e t N lo up o L f g s =
      ∑ α ∈ Cell.spatialWords t (N+1),
        ‖smoothJet e lo up o L s f hf α - smoothJet e lo up o L s g hg α‖^2 := by
  let F := fun α z => mixed e α f (liftCell lo up o L s z)
  let G := fun α z => mixed e α g (liftCell lo up o L s z)
  have regular (α : List κ) (_ : α ∈ Cell.spatialWords t (N+1)) :
      Integrable (fun z => ‖F α z - G α z‖^2) (Cell.cellVolume lo up) :=
    Spatial.integrable_slice _ (((cell_jet_continuous e lo up o L s f hf α).sub
      (cell_jet_continuous e lo up o L s g hg α)).norm.pow 2)
  refine (integral_finset_sum _ regular).trans (Finset.sum_congr rfl ?_)
  intro α _
  unfold smoothJet
  rw [← MemLp.toLp_sub,cell_norm_sq]
  rfl

theorem strong_cell [CompleteSpace E] (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (s : ℝ) (fᵢ : ℕ → D → E) (base : D → E)
    (hf : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (hb : ContDiff ℝ ∞ base)
    {B : ℝ} (bound : ∀ i, mass e t N lo up o L (fᵢ i) base s ≤ B)
    (cau : ∀ ζ : ℝ, 0 < ζ → ∃ h : ℕ, ∀ i ≥ h, ∀ j ≥ h,
      mass e t N lo up o L (fᵢ i) (fᵢ j) s ≤ ζ) :
    ∃ J : List κ → Lp E 2 (Cell.cellVolume lo up),
      (∀ α ∈ Cell.spatialWords t (N+1),
        Tendsto (fun i => smoothJet e lo up o L s (fᵢ i) (hf i) α) atTop (𝓝 (J α))) ∧
      (∑ α ∈ Cell.spatialWords t (N+1), ‖J α - smoothJet e lo up o L s base hb α‖^2) ≤ B := by
  let W := Cell.spatialWords t (N+1)
  let U := fun α i => smoothJet e lo up o L s (fᵢ i) (hf i) α
  let V := smoothJet e lo up o L s base hb
  let J := fun α => limUnder atTop (U α)
  have conv (α) (hα : α ∈ W) : Tendsto (U α) atTop (𝓝 (J α)) := by
    have seq : CauchySeq (U α) := by
      refine Metric.cauchySeq_iff.mpr ?_
      intro ε hε
      obtain ⟨h,small⟩ := cau ((ε/2)^2) (sq_pos_of_pos (half_pos hε))
      refine ⟨h,?_⟩
      intro i hi j hj
      have total : (∑ β ∈ W, ‖U β i - U β j‖^2) ≤ (ε/2)^2 :=
        (mass_eq_jet_sum e t N lo up o L s _ _ (hf i) (hf j)).symm.le.trans (small i hi j hj)
      have one : ‖U α i - U α j‖^2 ≤ (ε/2)^2 :=
        (Finset.single_le_sum (f := fun β => ‖U β i - U β j‖^2)
          (fun _ _ => sq_nonneg _) hα).trans total
      rw [dist_eq_norm]
      exact (le_of_sq_le_sq one (half_pos hε).le).trans_lt (half_lt_self hε)
    obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete seq
    change Tendsto (U α) atTop (𝓝 (limUnder atTop (U α)))
    rwa [hq.limUnder_eq]
  refine ⟨J,conv,?_⟩
  have total : Tendsto (fun i => ∑ α ∈ W, ‖U α i - V α‖^2) atTop
      (𝓝 (∑ α ∈ W, ‖J α - V α‖^2)) :=
    tendsto_finset_sum W fun α hα => ((conv α hα).sub tendsto_const_nhds).norm.pow 2
  exact le_of_tendsto' total fun i =>
    (mass_eq_jet_sum e t N lo up o L s _ _ (hf i) hb).symm.le.trans (bound i)

end
end Cusp.Reg
