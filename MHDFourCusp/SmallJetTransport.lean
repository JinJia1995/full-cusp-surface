import MHDFourCusp.SmallJetSample
import MHDFourCusp.LowerMatrixTrace

/-!
# Propagating the small jet bounds on a regular prefix

A change of size ε² in every variable and every first derivative
increases the constant in the jet estimates by at most one. We
estimate this change in the original coordinates. If the unscaled
first and second derivatives are bounded by C, the variation over
an interval of length 2 ε⁵⁰ is at most 2 C ε⁵⁰. Thus the smallness
condition is just 2 C ε⁴⁸ ≤ 1.

Only the initial germs have to agree. The time restriction for a
matching chart follows from the spacing trace and the compression
estimate on the new chart.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallCoefficient

variable {z z' : Q} {d d' : Index → Q} {ε A s : ℝ}

private theorem add_allowance {F : Type} [NormedAddCommGroup F] {u v : F}
    (h : ‖v‖ ≤ A*s) (h' : ‖u-v‖ ≤ ε^2) (hs : ε^2 ≤ s) : ‖u‖ ≤ (A+1)*s := by
  have hv := (norm_sub_norm_le u v).trans (h'.trans hs)
  rw [add_mul,one_mul]
  exact (sub_le_iff_le_add'.mp hv).trans (add_le_add h le_rfl)

theorem Jet.change (h : Jet z d ε A) (he : 0 < ε) (hu : ε ≤ 1)
    (hz : ‖z'-z‖ ≤ ε^2) (hd : ∀ j, ‖d' j-d j‖ ≤ ε^2) :
    Jet z' d' ε (A+1) := by
  have hs : ε^2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_left he.le hu
  have hr (p q : Q) (hp : ‖p-q‖ ≤ ε^2) : ‖p.2.2-q.2.2‖ ≤ ε^2 :=
    (norm_snd_le _).trans ((norm_snd_le _).trans hp)
  have hj (j) : ‖(d' j).2.1.1-(d j).2.1.1‖ ≤ ε^2 :=
    (norm_fst_le _).trans ((norm_fst_le _).trans ((norm_snd_le _).trans (hd j)))
  refine ⟨add_allowance h.residual (hr _ _ hz) le_rfl,fun j => ?_,fun j => ?_,
    fun j => add_allowance (h.weak j) (hr _ _ (hd j)) le_rfl,?_,fun j hk => ?_⟩
  · exact add_allowance (h.physical j) ((norm_fst_le _).trans (hd j)) hs
  · exact add_allowance (h.tilt j)
      ((norm_snd_le _).trans ((norm_fst_le _).trans ((norm_snd_le _).trans (hd j)))) hs
  · simpa only [Real.norm_eq_abs,mul_one] using add_allowance
      (show ‖(d normalIndex).2.1.1‖ ≤ A*1 by rw [mul_one,Real.norm_eq_abs]; exact h.label)
      (hj normalIndex) (hs.trans hu)
  · rw [← Real.norm_eq_abs]
    exact add_allowance (by rw [Real.norm_eq_abs]; exact h.other j hk) (hj j) hs

end MHDFourCusp.MHD.PressureWord.SmallCoefficient

namespace MHDFourCusp.Terminal.EntranceCell
open Cusp MHD Set Filter Topology
open MHD.Pressure ClockVariation
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord.SmallCoefficient (Low)
open MHD.PressureWord.LowerMatrix (jet_change)

variable {A ε D D₂ R κ c C N : ℝ} {i : Family} {B b : Box}
  {f g : PressureRows.Chart} {v : ℝ → ℝ}

def SmallJetFace (B : Box) (f : PressureRows.Chart) (ε A : ℝ) :=
  ∀ z ∈ Icc B.lo B.hi, Low f (event B.start z) ε A

theorem SmallJetFace.of_box (h : B.On (fun z => Low f z ε A)) : SmallJetFace B f ε A :=
  h _ (left_mem_Icc.mpr B.time)

theorem SmallJetFace.transfer (h : SmallJetFace B f ε A) (hm : MatchesFace B f b g) :
    SmallJetFace b g ε A := by
  unfold SmallJetFace
  rw [hm.cell,hm.time]
  intro z hz
  have hs := hm.state_germ z hz
  have he : PressureWord.gradient (state g) (event B.start z) =
      PressureWord.gradient (state f) (event B.start z) := by
    funext j
    rw [PressureWord.gradient,step,Chain.directional,hs.fderiv_eq]
    rfl
  unfold Low
  rw [hs.eq_of_nhds,he]
  exact h z hz

theorem eventually_small_jet_change (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 2*C*ε^48 ≤ 1 := by
  have hh : ContinuousAt (fun ε : ℝ => 2*C*ε^48) 0 := by fun_prop
  have he := hh.eventually_lt (continuousAt_const (y := (1:ℝ))) (by simp)
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

private theorem jet_change_le_square (h : Strip B f v)
    (hC : 0 ≤ C) (hs : 2*C*ε^48 ≤ 1) (hl : B.stop-B.start ≤ 2*ε^50)
    (α : Word) (hd : B.On (fun x => ‖step none (jet α (state f)) x‖ ≤ C)) :
    ∀ t ∈ Icc B.start B.stop, ∀ z ∈ Icc B.lo B.hi,
      ‖jet α (state f) (event t z) - jet α (state f) (event B.start z)‖ ≤ ε^2 := by
  intro t ht z hz
  calc
    _ ≤ C * (t-B.start) := jet_change h α ht hz hd
    _ ≤ C * (2*ε^50) := mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 _).trans hl) hC
    _ = 2*C*ε^48*ε^2 := by ring
    _ ≤ ε^2 := mul_le_of_le_one_left (sq_nonneg _) hs

theorem SmallJetFace.propagate (h : SmallJetFace B f ε A) (ht : Tube B f v rest κ R D c)
    (hd : Second B f D₂) (he : 0 < ε) (hu : ε ≤ 1) (hD : 0 < D₂)
    (hs : 2 * max D D₂ * ε^48 ≤ 1) (hl : B.stop-B.start ≤ 2*ε^50) :
    B.On (fun z => Low f z ε (A+1)) := by
  have hm := (hD.trans_le (le_max_right D _)).le
  have h₀ := jet_change_le_square ht.toStrip hm hs hl []
    (fun s ht' z hz => (ht.derivative s ht' z hz none).trans (le_max_left _ _))
  have h₁ (j : PressureWord.Index) := jet_change_le_square ht.toStrip hm hs hl [j]
    (fun s ht' z hz => (hd s ht' z hz j none).trans (le_max_right _ _))
  intro s ht' z hz
  exact (h z hz).change he hu (h₀ s ht' z hz) (fun j => h₁ j s ht' z hz)

theorem SmallJetFace.continuation (h : SmallJetFace B f ε A) (hp : PressureTrace i B f ε R N)
    (hm : MatchesFace B f b g) (ht : Tube b g v rest κ R D (fraction i * ε))
    (hd : Second b g D₂) (he : 0 < ε) (hu : ε ≤ 1) (hD : 0 < D₂)
    (hs : 2 * max D D₂ * ε^48 ≤ 1) :
    b.On (fun z => Low g z ε (A+1)) := by
  have hh := (hp.transfer hm).duration ht he
  have hl : b.stop-b.start ≤ 2*ε^50 :=
    hh.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg he.le _))
  exact (h.transfer hm).propagate ht hd he hu hD hs hl

end MHDFourCusp.Terminal.EntranceCell
end
