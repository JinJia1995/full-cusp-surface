import MHDFourCusp.HighCollarBuffer

/-! The entrance can be cut off on a horizontal, transverse-periodic
physical slab. Compare the actual pressure labels with the reference
positions before making the cutoff. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional
open Cusp.FullAtlas
open FullBoundary (Development)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open scoped ContDiff
variable {ε D r R ρ L F ζ δ : ℝ} {N q p₀ P : ℕ}
  {C τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile} {i : Family}
  {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}
  {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

theorem plane_position_lipschitz (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    {s b l : ℝ} (hs : s ∈ Times ε τ i) (hb : |b| ≤ ρ) (hl : |l| ≤ ρ) :
    |w.Φ (s,b)-w.Φ (s,l)| ≤ price i ρ*|b-l| := by
  have he (v : ℝ) (hv : v ∈ Icc (-ρ) ρ) :
      HasDerivAt (fun b => w.Φ (s,b)) (w.J (s,v)) v :=
    w.spacing (g.box hs (abs_le.mpr hv))
  have hd (v : ℝ) (hv : v ∈ Icc (-ρ) ρ) : ‖deriv (fun b => w.Φ (s,b)) v‖ ≤ price i ρ := by
    rw [(he v hv).deriv,Real.norm_eq_abs,abs_of_pos (hg.price_bound h.time hs (abs_le.mpr hv)).1]
    exact (hg.price_bound h.time hs (abs_le.mpr hv)).2
  have hf := (convex_Icc (𝕜 := ℝ) (-ρ) ρ).norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (he v hv).differentiableAt) hd (abs_le.mp hl) (abs_le.mp hb)
  simpa only [Real.norm_eq_abs] using hf

theorem entrance_position_plane (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    {s l : ℝ} (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    |(chart u w ρ).Φ (event s l y)-w.Φ (s,l)| ≤ price i ρ*(ε^26/2) := by
  have ht := interior_subset hs
  have ho := g.old ht hl.le y
  have hΦ := (position_germ u w hs hl y).eq_of_nhds
  change (chart u w ρ).Φ (event s l y) = actualPosition u w ρ (event s l y) at hΦ
  rw [hΦ,actual_event]
  exact (plane_position_lipschitz h g hg ht ho.1.le (hl.le.trans (half_le_self g.size.1.le))).trans
    (mul_le_mul_of_nonneg_left (ho.2.2.trans (h.threshold.error (by have := h.gain; omega) i)) (zero_le_one.trans (price_one i ρ)))

theorem plane_collar_buffers (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : 0 < δ) (hw : δ ≤ ρ/4) {s : ℝ} (hs : s ∈ Times ε τ i) :
    let φ := fun l => w.Φ (s,l)
    lo i*δ^3/64 ≤ φ (-δ) - φ (-(5*δ/4)) ∧
    lo i*δ^3/64 ≤ φ (-(δ/4)) - φ (-(δ/2)) ∧
    lo i*δ^3/64 ≤ φ (δ/2) - φ (δ/4) ∧
    lo i*δ^3/64 ≤ φ (5*δ/4) - φ δ := by
  have hlabel (l : ℝ) (hl : l ∈ Icc (-(5*δ/4)) (5*δ/4)) : |l| ≤ ρ := by
    have hρ := g.size.1
    exact (abs_le.mpr hl).trans (by linarith only [hw,hρ])
  dsimp only
  apply collar_buffers (φ := fun l => w.Φ (s,l)) hd (lo_pos i) (J := fun l => w.J (s,l))
  · intro l hl
    exact w.spacing (g.box hs (hlabel l hl))
  intro l hl
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg h.time.pos.le (sub_nonneg.mpr (g.incoming s hs).2.le))) (lo_pos i).le).trans
    (hg.compare (g.incoming s hs) (hlabel l hl)).1

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.entrance_position_plane
#print axioms MHDFourCusp.Terminal.EntranceCell.plane_collar_buffers
