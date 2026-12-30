import MHDFourCusp.TiltedCurlScaled
import MHDFourCusp.PressureCell

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set MeasureTheory
open PressureRows (Chart)
open PressureEnergy (Box event)
open Recovery.Product (pulledScaledDensity pulledScaledRaw pulledStateJet pulledPositionJet)
open scoped ContDiff

theorem pulled_scaled_raw_continuousAt (q : Chart) (F : Point → Point)
    (ε : ℝ) (N : ℕ) (α : Word) (x : Point)
    (hF : ContDiffAt ℝ ∞ F x) (hS : Smooth q (F x)) :
    ContinuousAt (pulledScaledRaw q F ε N α) x := by
  have hw := (jet_smooth (hS.packed.comp x hF) α).continuousAt
  have hp := (jet_smooth (hS.graph.comp x hF) α).continuousAt
  have hJ : ContinuousAt (q.J ∘ F) x := (hS.packed.comp x hF).snd.fst.fst.continuousAt
  let w := fun z => SmallDensity.scaled ε (pulledStateJet q F α z)
  have hc : ContinuousAt w x := hw.fst.prodMk
    ((continuousAt_const.smul hw.snd.fst).prodMk hw.snd.snd)
  have hK : ContinuousAt (fun z => Equivalence.sq (w z).2.1.2) x := by
    simp only [Equivalence.sq,Fin.sum_univ_two]
    exact (((continuous_apply (0 : Fin 2)).continuousAt.comp hc.snd.fst.snd).norm.pow 2).add
      (((continuous_apply (1 : Fin 2)).continuousAt.comp hc.snd.fst.snd).norm.pow 2)
  have hR : ContinuousAt (fun z => Equivalence.sq (w z).2.2.2) x := by
    simp only [Equivalence.sq,Fin.sum_univ_two]
    exact (((continuous_apply (0 : Fin 2)).continuousAt.comp hc.snd.snd.snd).norm.pow 2).add
      (((continuous_apply (1 : Fin 2)).continuousAt.comp hc.snd.snd.snd).norm.pow 2)
  have hb : ContinuousAt (fun z => StripNorm.base (w z) (pulledPositionJet q F α z)) x :=
    ((hc.fst.norm.pow 2).add (hp.pow 2) |>.add (hc.snd.fst.fst.pow 2)).add hK
  have hr : ContinuousAt (fun z => StripNorm.state (w z)) x :=
    (hc.snd.snd.fst.norm.pow 2).add hR
  unfold pulledScaledRaw StripNorm.density
  by_cases h : α.length = N
  · simp only [if_pos h]
    exact (hb.add (hJ.mul hr)).add (hK.div hJ hS.valid.positive.ne')
  · simp only [if_neg h,add_zero]
    exact hb.add (hJ.mul hr)

/-- On a positive cut integrability is a consequence of smoothness and
compactness, with no quantitative lower bound on the spacing. -/
theorem affine_cut_density_integrable (b : Box) (q : Chart) (F : Point → Point)
    (s ε m : ℝ) (N : ℕ)
    (hF : ∀ z : Cell b, ContDiffAt ℝ ∞ F (event s z))
    (hS : ∀ z : Cell b, Smooth q (F (event s z))) :
    let dens := pulledScaledDensity q F ε N m
    let ν := Cusp.Cell.cellVolume b.lo b.hi
    Integrable (fun z : Cell b => dens (event s z)) ν ∧
      Integrable (fun z : Cell b => b.weight z * dens (event s z)) ν := by
  intro dens ν
  let x := fun z : Cell b => event s z
  have hx : Continuous x := Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)
  have hD (α : Word) : Continuous (fun z : Cell b => pulledScaledRaw q F ε N α (x z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (pulled_scaled_raw_continuousAt q F ε N α _ (hF z) (hS z)).comp (f := x) (x := z) hx.continuousAt
  have hCont : Continuous (fun z : Cell b => dens (event s z)) := by
    unfold dens pulledScaledDensity
    exact continuous_finset_sum _ fun α _ => continuous_const.mul (hD α)
  exact ⟨hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    ((b.weight_cont.comp continuous_subtype_val).mul hCont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)⟩

end MHDFourCusp.MHD.PressureWord.Top
