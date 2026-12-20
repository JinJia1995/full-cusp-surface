import EarlyCylinder
import CylinderSolve
import RestartCut

/-!
# From the initial perturbation to the auxiliary solution

The second cell contains the entire interval reached by the perturbation
at the restart. This inclusion also places the faces of the first cell
outside the region reached before the restart. Finite propagation then
identifies the two traces outside the second cell, where applying the
same cutoff preserves equality. The mass bound for the auxiliary
solution is fixed before choosing the initial perturbation.
-/
namespace Cusp.Reg
open Set Normal SimpleWave Strip Entry Weights MeasureTheory
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [Fintype ι] [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}
  {pre aux : Region e t (Axes.origin e t) ax.L E k N L} {first : MovingRegion pre ax.k}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {ν s p d x₀ D₀ : ℝ}
  {outer : Set E} {m : Measure (ℝ × Icc lo up)} {base : D → E}

set_option maxHeartbeats 1900000 in
theorem Geometry.data (geo : Geometry ax pre b A ν)
    (join : Handoff pre aux first s (restartCut l p d))
    (left : aux.lo ax.k < x₀-(D₀+ν*pre.stop)) (right : x₀+(D₀+ν*pre.stop) < aux.up ax.k)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    (widths₂ : ∀ i, i ≠ ax.k → aux.up i - aux.lo i = up i - lo i)
    {V g : D → E} (ref : Segment ax pre g pre.stop V) (room : pre.Reference V)
    (hg : ContDiff ℝ ∞ g) (P : E) (Z : D → E)
    (auxRef : aux.Cauchy (modify (restartCut l p d) P V) Z) (room₂ : aux.Reference Z)
    (per : Cone.Transverse aux.lo aux.up (Axes.origin e t) ax.L ax.k aux.start aux.stop Z Z)
    (solve : NeighborSolve ax aux (modify (restartCut l p d) P V) outer m base)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ B : ℝ, 0 < δ ∧ ∀ f : D → E, ContDiff ℝ ∞ f →
      (∀ x, θ x = 0 → D₀ ≤ |l x-x₀| → f x = g x) → LocalAdvance ax pre V η f →
      mass e t N pre.lo pre.up (Axes.origin e t) ax.L f g 0 ≤ δ^2 →
      ∃ U, Segment ax pre f pre.stop U ∧ pre.Cauchy f U ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ Y, Prepared pre aux ax.k (restartCut l p d) P U V Y Z ∧
          Tube ax aux (aux.start-ε) (aux.stop+ε) Y ∧
          (∀ x, θ x = aux.start → Y x = modify (restartCut l p d) P U x) ∧
          (∀ τ ∈ Icc aux.start aux.stop, ∀ z, Y (ax.cylinder τ z) ∈ outer) ∧
          (∀ τ ∈ Icc aux.start aux.stop, Integrable (fun z =>
            spatialDensity e t (2*sob (n+1)+1) Y base (ax.cylinder τ z)) m) ∧
          ContinuousOn (fun τ => ∫ z, spatialDensity e t (2*sob (n+1)+1) Y base
            (ax.cylinder τ z) ∂m) (Icc aux.start aux.stop) ∧
          ∀ τ ∈ Icc aux.start aux.stop,
            (∫ z, spatialDensity e t (2*sob (n+1)+1) Y base (ax.cylinder τ z) ∂m) ≤ B := by
  have time : 0 ≤ pre.stop := join.start ▸ pre.times
  obtain ⟨low,high⟩ := first.d.outer (pre.times.trans_eq join.stop)
  have left₁ := ((low.trans join.left) ax.k).trans_lt left
  have right₁ := right.trans_le ((join.right.trans high) ax.k)
  obtain ⟨δ₁,h₁,early⟩ := geo.advance join.start left₁ right₁ widths ref room hg hη
  obtain ⟨δ₂,B,h₂,restart⟩ := prepare_cylinder join widths₂ P V Z auxRef room₂ per solve
  have pos := lt_min h₁ h₂
  refine ⟨min δ₁ δ₂,B,pos,?_⟩
  intro f hf outside flow small
  obtain ⟨U,seg,sol,live⟩ := early f hf outside flow
    (small.trans (pow_le_pow_left₀ pos.le (min_le_left _ _) 2))
  have mass₀ := sol.mass_eq (ref.cauchy join.start) join.span hf hg
  rw [join.start] at mass₀
  refine ⟨U,seg,sol,restart U live ?_ ?_
    (mass₀.le.trans (small.trans (pow_le_pow_left₀ pos.le (min_le_right _ _) 2)))⟩
  · intro i x
    rw [modify,modify,seg.tube.per i x,restartCut,restartCut,map_add,
      (ax.common_period i).2,add_zero]
  · intro x hx far
    have clock : θ x = pre.stop := (hx.trans join.restart).trans join.stop.symm
    have dist : D₀ + ν * |θ x - 0| < |l x - x₀| := by
      rw [clock,sub_zero,abs_of_nonneg time]
      by_contra! near
      obtain ⟨lower,upper⟩ := abs_le.mp near
      exact far ⟨by linarith only [lower,left],by linarith only [upper,right]⟩
    obtain ⟨u,hu,us⟩ := seg.padded
    obtain ⟨v,hv,vs⟩ := ref.padded
    have pad := lt_min hu hv
    have firstTime : (0 : ℝ) ∈ Ioo (-(min u v)) (pre.stop + min u v) :=
      ⟨neg_neg_of_pos pad,add_pos_of_nonneg_of_pos time pad⟩
    have lastTime : θ x ∈ Ioo (-(min u v)) (pre.stop + min u v) := by
      rw [clock]
      exact ⟨firstTime.1.trans_le time,lt_add_of_pos_right _ pad⟩
    have same := geo.outside
      (us.restrict (Icc_subset_Icc (neg_le_neg (min_le_left u v))
        (add_le_add le_rfl (min_le_left u v))))
      (vs.restrict (Icc_subset_Icc (neg_le_neg (min_le_right u v))
        (add_le_add le_rfl (min_le_right u v)))) firstTime
      (fun z hz gap => (seg.trace z hz).trans ((outside z hz gap).trans (ref.trace z hz).symm))
      lastTime dist
    rw [modify,modify,same.eq_of_nhds]

end Cusp.Reg
