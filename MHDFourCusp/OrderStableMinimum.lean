import MHDFourCusp.OrderBasin

/-!
# Stability of a negative nondegenerate minimum under uniform perturbation
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Localization (Minimum)
variable {f g : ℝ → ℝ} {a τ D r η : ℝ}

def CloseSlope (f g : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ x, |g x - f x| < δ ∧ |deriv (deriv g) x - deriv (deriv f) x| < δ

theorem value_close {b σ δ : ℝ} (h : Minimum f a τ) (k : Minimum g b σ)
    (close : CloseSlope f g δ) : dist (g b) (f a) < δ := by
  have hf : f a ≤ f b := by
    rcases eq_or_ne b a with rfl|ne
    · exact le_rfl
    · exact (h.strict b ne).le
  have hg : g b ≤ g a := by
    rcases eq_or_ne a b with rfl|ne
    · exact le_rfl
    · exact (k.strict a ne).le
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [hf,(abs_lt.mp (close b).1).1]
  · linarith only [hg,(abs_lt.mp (close a).1).2]

theorem stable_minimum (h : Minimum f a τ) (hs : ∀ x, D < |x| → f x = 0)
    (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ g, ContDiff ℝ ∞ g → CloseSlope f g δ →
      ∃ b σ, Minimum g b σ ∧ dist b a < η ∧ dist σ τ < η := by
  have hn := neg_pos.mpr h.negative
  have hc := half_pos h.curvature
  have continuous : Continuous (deriv (deriv f)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp h.smooth).2).2.continuous
  have inv : ContinuousAt (fun v : ℝ => (1:ℝ)/(-v)) (f a) :=
    continuousAt_const.div continuousAt_id.neg hn.ne'
  obtain ⟨ζ,hζ,control⟩ := Metric.continuousAt_iff.mp inv η hη
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const continuous).mem_nhds (half_lt_self h.curvature))
  have rad := lt_min hr hη
  obtain ⟨κ,hκ,margin⟩ := outside_gap h hs rad
  let δ := min (-f a) (min ζ (min (κ/2) (deriv (deriv f) a/2)))
  refine ⟨δ,lt_min hn (lt_min hζ (lt_min (half_pos hκ) hc)),?_⟩
  intro g hg close
  have upper := (abs_lt.mp (close a).1).2
  have neg : g a < 0 := by
    have : δ ≤ -f a := min_le_left _ _
    linarith only [upper,this]
  have far (x) (hx : x ∉ Metric.ball a (min r η)) : g a < g x := by
    have : δ ≤ κ/2 := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [this,margin x hx,upper,(abs_lt.mp (close x).1).1]
  have curv (x) (hx : x ∈ Metric.ball a (min r η)) : 0 < deriv (deriv g) x := by
    have : δ ≤ deriv (deriv f) a/2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hx' : deriv (deriv f) a/2 < deriv (deriv f) x :=
      inside (Metric.ball_subset_ball (min_le_left _ _) hx)
    linarith only [this,hx',(abs_lt.mp (close x).2).1]
  obtain ⟨b,hb,k⟩ := inner_minimum hg rad neg far curv
  refine ⟨b,_,k,(lt_min_iff.mp (Metric.mem_ball.mp hb)).2,?_⟩
  rw [h.time]
  exact control ((value_close h k close).trans_le
    ((min_le_right _ _).trans (min_le_left _ _)))

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.value_close
#print axioms MHDFourCusp.MHD.General.Prescribed.stable_minimum
