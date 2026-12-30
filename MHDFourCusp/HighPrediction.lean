import MHDFourCusp.HighTraceBudget
import MHDFourCusp.FourTerminal

/-!
# Predicting the remaining time with the actual rate at each label

Each initial label has its own affine approximation to the spacing.
We compare the terminal spacing with this approximation before
taking any minimum. This keeps the variation of the initial rate.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open Top (Tube Cell level μ)
open Hierarchy (direct)
open Sobolev (Embeds path factor)
open scoped ContDiff

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State}
  {r R D c s t A M C L Y : ℝ} {N : ℕ} {β : Word} {z : Space}
open Hierarchy (translate translate_eq in_cell)
open PressureEnergy (line vec)
variable {x : Cell b} {f g v : Cell b → Q} {X : Cell b → ℝ} {K W : Set Q}
variable {d e g₃ : Cell b → Q} {κ j : ℝ}
open Cusp.FullBoundary (Problem Development Greatest)
open PressureRows (db)
variable {P : Problem 2 State} {D₀ : Development P}


def slopeAt (b : Box) (q : Chart) (x : Cell b) :=
  -(values b q [none] b.start x).2.1.1

def delay (b : Box) (q : Chart) (x : Cell b) :=
  level b q b.start x / slopeAt b q x

namespace Until
variable (w : Until b q c Y) {H : ℝ}
include w

theorem slope_change (x : Cell b) (ht : t ∈ Ico b.start b.stop)
    (hH : b.stop-b.start ≤ H) :
    |(values b q [none] t x).2.1.1 - (values b q [none] b.start x).2.1.1| ≤ radius c Y H := by
  let d := values b q [none] t x - values b q [none] b.start x
  have hd : |d.2.1.1| ≤ ‖d‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le d.2.1).trans ((norm_fst_le d.2).trans (norm_snd_le d))
  have hm := w.modulus ht (left_mem_Icc.mpr ht.1) (β := [none]) (by decide) x
  have h₀ := w.spacing.speed
  have hy := w.cost_nonneg
  have he : |d.2.1.1| ≤ radius c Y H := (hd.trans hm).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      ((sub_le_sub_right ht.2.le _).trans hH) (by positivity))) (by positivity))
  change |(values b q [none] t x).2.1.1 - (values b q [none] b.start x).2.1.1| ≤ _ at he
  exact he

theorem frozen_slope (a : Face b q c Y f v) (hH : b.stop-b.start ≤ H)
    (x : Cell b) :
    |level b q b.start x - (f x).2.1.1 - slopeAt b q x*(b.stop-b.start)| ≤
      (radius c Y H)*(b.stop-b.start) := by
  let l := slopeAt b q x
  have hl : Tendsto (fun t => level b q t x) (𝓝[<] b.stop) (𝓝 (f x).2.1.1) :=
    (a.limit.tendsto_at x).snd_nhds.fst_nhds.fst_nhds
  have ht : Tendsto (fun t => t-b.start) (𝓝[<] b.stop) (𝓝 (b.stop-b.start)) :=
    (show Tendsto id (𝓝[<] b.stop) (𝓝 b.stop) from nhdsWithin_le_nhds).sub_const _
  apply le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.sub hl).sub (ht.const_mul l)).abs) (ht.const_mul (radius c Y H))
  filter_upwards [Ioo_mem_nhdsLT w.before] with t hu
  have hd (s) (hs : s ∈ Icc b.start t) :
      HasDerivAt (fun y => level b q y x) (spacingMap (values b q [none] s x)) s :=
    spacingMap.hasFDerivAt.comp_hasDerivAt s (Sobolev.path_deriv
      (w.smooth (show s ∈ Ico b.start b.stop from ⟨hs.1,hs.2.trans_lt hu.2⟩) x) [])
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope _ _ hu.1
    (HasDerivAt.continuousOn hd) (fun _ h => hd _ (Ioo_subset_Icc_self h))
  have he := w.slope_change x (show s ∈ Ico b.start b.stop from ⟨hs.1.le,hs.2.trans hu.2⟩) hH
  change |spacingMap (values b q [none] s x) + slopeAt b q x| ≤ _ at he
  rw [hs'] at he
  have hh := mul_le_mul_of_nonneg_right he (sub_pos.mpr hu.1).le
  have hh' : |((level b q t x - level b q b.start x) / (t-b.start) + l) * (t-b.start)| ≤
      (radius c Y H)*(t-b.start) := by
    rw [abs_mul,abs_of_pos (sub_pos.mpr hu.1)]
    exact hh
  rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr hu.1).ne'] at hh'
  change |level b q b.start x - level b q t x - l*(t-b.start)| ≤ _
  rw [show level b q b.start x - level b q t x - l*(t-b.start) =
    -(level b q t x - level b q b.start x + l*(t-b.start)) by ring, abs_neg]
  exact hh'


/-- A predictor computed on the incoming slice alone. -/
theorem first_delay (ng : NoGap b q) (hH : b.stop-b.start ≤ H) {e : ℝ}
    (he : 0 ≤ e) (hcost : radius c Y H * (b.stop-b.start) ≤ c*e) :
    |sInf (Set.range (delay b q)) - (b.stop-b.start)| ≤ e := by
  obtain ⟨f,v,a⟩ := w.face
  obtain ⟨y,hy⟩ := (a.contact w).mpr ng
  have low (x : Cell b) : c ≤ slopeAt b q x :=
    (w.speed (t := b.start) ⟨le_rfl,w.before⟩ x).1
  have err (x : Cell b) := abs_le.mp (((w.frozen_slope a hH x).trans hcost).trans
    (mul_le_mul_of_nonneg_right (low x) he))
  have h₁ : b.stop-b.start-e ∈ lowerBounds (Set.range (delay b q)) := by
    rintro _ ⟨x,rfl⟩
    exact (le_div_iff₀ (w.spacing.speed.trans_le (low x))).mpr
      (by linarith only [(err x).1,a.nonneg x])
  have h₂ : delay b q y ≤ b.stop-b.start+e := by
    change (f y).2.1.1 = 0 at hy
    exact (div_le_iff₀ (w.spacing.speed.trans_le (low y))).mpr (by linarith only [(err y).2,hy])
  have hm := le_csInf (show (Set.range (delay b q)).Nonempty from ⟨_,y,rfl⟩) h₁
  have hp := (csInf_le (show BddBelow (Set.range (delay b q)) from ⟨_,h₁⟩)
    (show delay b q y ∈ Set.range (delay b q) from ⟨y,rfl⟩)).trans h₂
  rw [abs_le]
  constructor <;> linarith only [hm,hp]

end Until
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
