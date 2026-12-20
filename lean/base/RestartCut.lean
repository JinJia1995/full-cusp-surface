import ConeStrip
import PlaneCell

/-!
# A longitudinal cutoff for the restart

We remove the central interval of radius d/2 and retain the original data
outside the interval of radius d. The two transition regions depend only
on the physical longitudinal coordinate. Thus the cutoff has every
transverse period, independently of the widths of the comparison cell.
-/
namespace Cusp.Reg
open Set SimpleWave Strip
open scoped ContDiff
noncomputable section

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {l : D →L[ℝ] ℝ} {b d : ℝ} {x : D}

def restartCut (l : D →L[ℝ] ℝ) (b d : ℝ) (x : D) : ℝ :=
  1 - taper d (l x - b)

theorem restartCut_smooth (l : D →L[ℝ] ℝ) (b : ℝ) {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ ∞ (restartCut l b d) :=
  contDiff_const.sub ((taper_spec hd).1.comp (l.contDiff.sub contDiff_const))

theorem restartCut_zero (hd : 0 < d) (h : |l x - b| ≤ d/2) : restartCut l b d x = 0 := by
  rw [restartCut,(taper_spec hd).2.2.2.2.1 _ h,sub_self]

theorem restartCut_one (hd : 0 < d) (h : d ≤ |l x - b|) : restartCut l b d x = 1 := by
  rw [restartCut,taper]
  rw [abs_eq_max_neg,le_max_iff] at h
  rcases h with right | left
  · have zero : (d - (l x - b))/(d/2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr right) (half_pos hd).le
    rw [coneStep_zero zero,mul_zero,sub_zero]
  · have zero : (d + (l x - b))/(d/2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [left]) (half_pos hd).le
    rw [coneStep_zero zero,zero_mul,sub_zero]

theorem restartCut_range (l : D →L[ℝ] ℝ) (b : ℝ) {d : ℝ} (hd : 0 < d) (x : D) :
    restartCut l b d x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨lower,upper⟩ := (taper_spec hd).2.2.2.1 (l x - b)
  exact ⟨sub_nonneg.mpr upper,sub_le_self _ lower⟩

variable {ι : Type} {κ : Type*} {e : κ → D} {t a : κ} {y : ι → κ}
  {θ : D →L[ℝ] ℝ} {n : ℕ} {lo up : Point n} {R : ℝ}

theorem restartCut_period (ax : Axes e t a y θ l lo up R) (low high : Point n)
    (s v b d : ℝ) :
    Cone.Transverse low high (Axes.origin e t) ax.L ax.k s v
      (restartCut l b d) (restartCut l b d) := by
  intro τ _ i hi z w pair
  let shift := liftCell low high (Axes.origin e t) ax.L τ w -
    liftCell low high (Axes.origin e t) ax.L τ z
  have fixed : l shift = 0 := by
    unfold StripNorm.cellPair at pair
    simp [shift,liftCell,ax.read,pair,Pi.single_eq_of_ne hi.symm]
  have period : Function.Periodic (restartCut l b d) shift := by
    intro u
    rw [restartCut,restartCut,map_add,fixed,add_zero]
  exact ⟨period,period⟩

end
end Cusp.Reg
