import MHDFourCusp.LowerMatrixTrace
import MHDFourCusp.SmallMassRaw
import MHDFourCusp.PressureValueBound

/-!
# Passing the entrance bound to another regular development

Only the germs of the packed state agree on the initial face.
The graph itself need not have the same additive constant. Its
normal and transverse derivatives belong to the packed state,
and its time derivative follows from the value equation. This
determines every positive order of position on the common face.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureWord.Hierarchy (sliceBound)
variable {f g : PressureRows.Chart} {B b : Box} {n : ℕ} {A : ℝ}

namespace MatchesFace

private theorem position_step {x : Point} (hf : Smooth f x) (hg : Smooth g x)
    (he : g.e = f.e) (hs : state g =ᶠ[𝓝 x] state f) (j : PressureWord.Index) :
    step j g.Φ =ᶠ[𝓝 x] step j f.Φ := by
  cases j with
  | none =>
    refine hg.values.2.trans (Filter.EventuallyEq.trans ?_ hf.values.2.symm)
    filter_upwards [hs] with y hy
    simp only [Top.rhs,Function.comp_apply,he,hy]
  | some j =>
    cases j using Fin.cases with
    | zero => exact hs.fun_comp (fun w : Q => w.2.1.1)
    | succ k => exact hs.fun_comp (fun w : Q => w.2.1.2 k)

theorem position_jet {x : Point} (hf : Smooth f x) (hg : Smooth g x)
    (he : g.e = f.e) (hs : state g =ᶠ[𝓝 x] state f) {α : Word} (hα : 0 < α.length) :
    jet α g.Φ x = jet α f.Φ x := by
  cases α with
  | nil => exact False.elim (by simp at hα)
  | cons j β =>
    rw [jet_cons,jet_cons]
    exact (jet_congr (position_step hf hg he hs j) β).eq_of_nhds

theorem slice (m : MatchesFace B f b g) (hf : B.On (Smooth f)) (hg : b.On (Smooth g))
    (he : g.e = f.e) (hn : 0 < n) (hb : sliceBound B f n A B.start) :
    sliceBound b g n A b.start := by
  intro α ha z hz
  have h₁ := hg _ (left_mem_Icc.mpr b.time) z hz
  rw [m.cell] at hz
  rw [m.time] at h₁ ⊢
  have h₀ := hf _ (left_mem_Icc.mpr B.time) z hz
  have hs := m.state_germ _ hz
  have hp := ((Hierarchy.mem_positive hn).mp ha).1
  rw [(jet_congr hs α).eq_of_nhds,position_jet h₀ h₁ he hs hp]
  exact hb α ha z hz

/-- Equality of all spacings is enough to transfer the clock, even
when there is more than one minimizer. -/
theorem minimum_eq (m : MatchesFace B f b g) :
    Top.μ b g b.start = Top.μ B f B.start := by
  have eq (z) (hz : z ∈ Icc B.lo B.hi) :
      g.J (event b.start z) = f.J (event B.start z) := by
    rw [m.time]
    exact congrArg (fun u : Q => u.2.1.1) (m.state_germ z hz).eq_of_nhds
  refine congrArg sInf (Set.ext fun s => ?_)
  constructor
  · rintro ⟨z,rfl⟩
    have hz : z.val ∈ Icc B.lo B.hi := m.cell ▸ z.property
    exact ⟨⟨z.val,hz⟩,(eq z.val hz).symm⟩
  rintro ⟨z,rfl⟩
  exact ⟨⟨z.val,m.cell.symm ▸ z.property⟩,eq z.val z.property⟩

/-- Equality of the initial norm is independent of the choice of
normal multiplier. The spatial cutoff remains the same. -/
theorem direct_eq (m : MatchesFace B f b g) (hf : B.On (Smooth f)) (hg : b.On (Smooth g))
    (he : g.e = f.e) (hχ : b.χ = B.χ) (hn : 0 < n) (ε : ℝ) :
    SmallDensity.direct ε b g n b.start = SmallDensity.direct ε B f n B.start := by
  unfold SmallDensity.direct Hierarchy.weighted
  rw [m.minimum_eq]
  refine Finset.sum_congr rfl fun α hα => congrArg₂ (· * ·) rfl ?_
  unfold Box.mass Box.weight
  rw [m.cell,hχ]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro z hz
  have hz' : z ∈ Icc b.lo b.hi := m.cell.symm ▸ hz
  have h₁ := hg _ (left_mem_Icc.mpr b.time) z hz'
  rw [m.time] at h₁ ⊢
  have h₀ := hf _ (left_mem_Icc.mpr B.time) z hz
  have hs := m.state_germ _ hz
  have hj : g.J (event B.start z) = f.J (event B.start z) :=
    congrArg (fun v : Q => v.2.1.1) hs.eq_of_nhds
  have hp := ((Hierarchy.mem_positive hn).mp hα).1
  simp only [SmallDensity.raw]
  rw [hj,(jet_congr hs α).eq_of_nhds,position_jet h₀ h₁ he hs hp]

end MatchesFace
end MHDFourCusp.Terminal.EntranceCell
end
