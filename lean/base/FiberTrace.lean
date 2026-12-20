import FiberJet

/-!
# Restricting the spacing to a longitudinal line

The representative of each label is chosen independently of time.
On this line the error is the difference between the spacings.
The estimate for the first derivative of the error gives a factor
equal to the distance between labels.
-/
namespace Cusp.SimpleWave.Axes
open Set Strip
noncomputable section

variable {ι : Type} {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ} (ax : Axes e t a y θ l lo up R)

theorem label_mem (z : Icc lo up) : z.val ax.k ∈ Icc (-R) R :=
  ⟨ax.left.ge.trans (z.property.1 ax.k),(z.property.2 ax.k).trans ax.right.le⟩

/-- The value outside the label interval is immaterial. -/
def withLabel (z : Icc lo up) (p : ℝ) : Icc lo up :=
  if hp : p ∈ Icc (-R) R then
    ⟨Function.update z.val ax.k p,by
      have bd (i) : lo i ≤ Function.update z.val ax.k p i ∧ Function.update z.val ax.k p i ≤ up i := by
        by_cases hi : i = ax.k
        · subst i
          rw [Function.update_self,ax.left,ax.right]
          exact hp
        · rw [Function.update_of_ne hi]
          exact ⟨z.property.1 i,z.property.2 i⟩
      exact ⟨fun i => (bd i).1, fun i => (bd i).2⟩⟩
  else z

theorem withLabel_self (z : Icc lo up) : ax.withLabel z (z.val ax.k) = z := by
  apply Subtype.ext
  simp [withLabel,ax.label_mem z]

theorem point_withLabel (s : ℝ) (z : Icc lo up) {p : ℝ} (hp : p ∈ Icc (-R) R) :
    ax.point s (ax.withLabel z p) = ax.labelLine s z p := by
  have he : (ax.withLabel z p).val = z.val + (p-z.val ax.k) • (Pi.single ax.k 1 : Point n) := by
    funext i
    by_cases hi : i = ax.k
    · subst i
      simp [withLabel,hp]
    · simp [withLabel,hp,Function.update_of_ne hi,Pi.single_eq_of_ne hi]
  rw [labelLine,(ax.at_point s z).2]
  unfold point
  rw [he,map_add,map_smul,ax.normal,add_assoc]

end
end Cusp.SimpleWave.Axes

namespace Cusp.StripNorm.GraphInterval
open Set Strip Frame Chain Weights SimpleWave
open scoped ContDiff
noncomputable section

variable {ι E κ : Type} {D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {ψ : D → ℝ}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ s Tmax R : ℝ} {n : ℕ} {lo up : Point n} {period : ι → D}
  {ax : Axes e t a y θ l lo up R}
  (g : GraphInterval e t a y b S ax.point r l A U₀ period t₀ Tmax)

theorem line_value {ξ speed : ℝ → ℝ} {Γ : ℝ → E}
    (hr : r = planeState ι l θ Γ ξ speed) (s : ℝ) (z : Icc lo up) (p : ℝ) :
    g.fiberJet s z [] p + (deriv ξ p + s * deriv speed p) = (g.q (ax.labelLine s z p)).2.1.1 := by
  rw [g.fiberJet_sub]
  change (g.q _).2.1.1 - (r _).2.1.1 + _ = _
  simp only [hr,planeState,(ax.labelLine_coord s z p).1,(ax.labelLine_coord s z p).2,
    sub_add_cancel]

variable [Fintype κ] [DecidableEq κ] {δ : ℝ}

theorem line_tilt (hψ : ContDiff ℝ ∞ ψ) (hlo : g.low (n+1) ψ s ≤ δ)
    (z : Icc lo up) {p : ℝ} (hp : p ∈ Icc (-R) R) :
    |g.fiberJet s z [] p - g.fiberJet s z [] 0| ≤ δ * |p| := by
  have ht : 0 < R := by linarith only [ax.positive,ax.narrow]
  have zero : (0:ℝ) ∈ Icc (-R) R := ⟨neg_nonpos.mpr ht.le,ht.le⟩
  have bd : ∀ u ∈ Icc (-R) R, ‖deriv (g.fiberJet s z []) u‖ ≤ δ := by
    intro u hu
    rw [(g.fiberJet_deriv s z [] u).deriv,Real.norm_eq_abs]
    exact g.fiberJet_le hψ hlo z [a] (by simp) hu
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := g.fiberJet s z []) (fun x _ => (g.fiberJet_deriv s z [] x).differentiableAt)
    bd (convex_Icc _ _) zero hp
  rwa [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at h

end
end Cusp.StripNorm.GraphInterval
