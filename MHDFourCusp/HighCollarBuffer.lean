import MHDFourCusp.EntranceShape
import MHDFourCusp.EntranceCellSmooth

/-! Uniform physical longitudinal space for a local restart.  We only
need a fixed positive buffer, so the mean value theorem suffices. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open Cusp.FullAtlas
open scoped ContDiff

theorem interval_buffer {φ J : ℝ → ℝ} {a b k : ℝ} (hab : a < b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt φ (J s) s)
    (hl : ∀ s ∈ Icc a b, k ≤ J s) :
    k*(b-a) ≤ φ b-φ a := by
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope φ J hab
    (HasDerivAt.continuousOn hd) (fun s hs => hd s (Ioo_subset_Icc_self hs))
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp ((hl s (Ioo_subset_Icc_self hs)).trans_eq h)

theorem collar_buffers {φ J : ℝ → ℝ} {δ ℓ : ℝ} (hd : 0 < δ) (hℓ : 0 < ℓ)
    (h : ∀ s ∈ Icc (-(5*δ/4)) (5*δ/4), HasDerivAt φ (J s) s)
    (hl : ∀ s ∈ Icc (-(5*δ/4)) (5*δ/4), ℓ*s^2 ≤ J s) :
    ℓ*δ^3/64 ≤ φ (-δ) - φ (-(5*δ/4)) ∧
    ℓ*δ^3/64 ≤ φ (-(δ/4)) - φ (-(δ/2)) ∧
    ℓ*δ^3/64 ≤ φ (δ/2) - φ (δ/4) ∧
    ℓ*δ^3/64 ≤ φ (5*δ/4) - φ δ := by
  have bound (a b : ℝ) (hab : a < b) (hwidth : δ/4 ≤ b-a)
      (hin : Icc a b ⊆ Icc (-(5*δ/4)) (5*δ/4))
      (hfar : ∀ z ∈ Icc a b, δ/4 ≤ |z|) : ℓ*δ^3/64 ≤ φ b-φ a := by
    have h₀ : ℓ*(δ/4)^2 * (δ/4) ≤ ℓ*(δ/4)^2*(b-a) :=
      mul_le_mul_of_nonneg_left hwidth (mul_nonneg hℓ.le (sq_nonneg _))
    have h₁ := interval_buffer hab (fun s hs => h s (hin hs)) (k := ℓ*(δ/4)^2)
      (fun s hs => (mul_le_mul_of_nonneg_left
        (by simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ δ/4) (hfar s hs) 2)
        hℓ.le).trans (hl s (hin hs)))
    exact (le_of_eq (by ring)).trans (h₀.trans h₁)
  refine ⟨bound _ _ (by linarith only [hd]) (by linarith only [hd]) ?_ ?_,
    bound _ _ (by linarith only [hd]) (by linarith only [hd]) ?_ ?_,
    bound _ _ (by linarith only [hd]) (by linarith only [hd]) ?_ ?_,
    bound _ _ (by linarith only [hd]) (by linarith only [hd]) ?_ ?_⟩
  · intro z hz; exact ⟨by linarith only [hz.1,hd],by linarith only [hz.2,hd]⟩
  · intro z hz; rw [le_abs]; right; linarith only [hz.2,hd]
  · intro z hz; exact ⟨by linarith only [hz.1,hd],by linarith only [hz.2,hd]⟩
  · intro z hz; rw [le_abs]; right; linarith only [hz.2,hd]
  · intro z hz; exact ⟨by linarith only [hz.1,hd],by linarith only [hz.2,hd]⟩
  · intro z hz; rw [le_abs]; left; linarith only [hz.1,hd]
  · intro z hz; exact ⟨by linarith only [hz.1,hd],by linarith only [hz.2,hd]⟩
  · intro z hz; rw [le_abs]; left; linarith only [hz.1,hd]

open Cusp.FullBoundary MHD.Pressure Regional
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
variable {ε D r R ρ L F ζ δ : ℝ} {N q p₀ P : ℕ}
  {C τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile} {i : Family}
  {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i}
  {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

theorem collar_buffers_actual (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) {s : ℝ} (hs : s ∈ interior (Times ε τ i)) (y : Y 2) :
    let φ := fun a => (chart u w ρ).Φ (event s a y)
    lower i*δ^3/64 ≤ φ (-δ) - φ (-(5*δ/4)) ∧
    lower i*δ^3/64 ≤ φ (-(δ/4)) - φ (-(δ/2)) ∧
    lower i*δ^3/64 ≤ φ (δ/2) - φ (δ/4) ∧
    lower i*δ^3/64 ≤ φ (5*δ/4) - φ δ := by
  have hlabel (l : ℝ) (hl : l ∈ Icc (-(5*δ/4)) (5*δ/4)) : |l| < ρ/2 := by
    have hρ := g.size.1
    exact (abs_le.mpr hl).trans_lt (by linarith only [hw,hρ])
  dsimp only
  apply collar_buffers (φ := fun l => (chart u w ρ).Φ (event s l y)) hd (lower_pos i) (J := fun l => (chart u w ρ).J (event s l y))
  · intro l hl
    have hφ : ContDiffAt ℝ ∞ (chart u w ρ).Φ (event s l y) :=
      (g.at_level hs (hlabel l hl) y).2.2.1.congr_of_eventuallyEq (position_germ u w hs (hlabel l hl) y)
    exact Terminal.Reading.along hφ
  intro l hl
  rw [(spacing_germ t hs (hlabel l hl) y).eq_of_nhds]
  have hl' := (g.incoming s (interior_subset hs)).2
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg h.time.pos.le
    (sub_nonneg.mpr hl'.le))) (lower_pos i).le).trans
      (g.shape hg h.threshold h.gain hs (hlabel l hl) y).1

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.collar_buffers

#print axioms MHDFourCusp.Terminal.EntranceCell.collar_buffers_actual
