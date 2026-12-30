import MHDFourCusp.GeneralEndpointContact
import MHDFourCusp.GeneralEndpointSigns

/-!
# Pointwise terminal analysis with a common error constant

Four strict inequalities suffice for the truncation and signs in the
whole comparison window. All quantities to be maximized are explicit.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.Localization.Profile
open Set Filter Topology FirstContact

def endpointCost (d : Profile) (K D δ g C : ℝ) : ℝ :=
  C + |d.firstCost K D δ C / d.curvature| + |d.secondCost K D δ + d.τ*K*C| +
    |D+K+K*C| + abs (D+K*C/|g|)

variable {d : Profile} {S : Set ℝ} {η L K D δ r ε g C M : ℝ}

theorem endpoint_at (hbase : d.Control S η L) (h : d.DerivativeControl S K)
    (hg : g ≠ 0) (hD : 0 ≤ D) (hδ : 0 < δ) (hr : 0 < r) (hn : d.Narrow K r)
    (he : 0 < ε) (he' : ε ≤ 1)
    (ha' : d.lowerCost η L D δ * ε < d.k*δ)
    (hb' : 2*d.lowerCost η L D δ * ε^2 < η/2*r^2)
    (hs₁ : d.secondCost K D δ * ε ≤ d.curvature/4) (hs₂ : (D+K)*ε ≤ d.k/4)
    (hC : d.contactCost η L D δ ≤ C) (hM : d.endpointCost K D δ g C ≤ M)
    {T : ℝ} {U : Set (ℝ × ℝ)} {J X v G A : Scalar}
    (hreg : d.JetRegion S D δ r g ε T U J X v G A) :
    ∃ a, d.Cusp δ r g ε T M J X v G a := by
  obtain ⟨hcap,a,ha,hz,hz',hl'⟩ := hbase.contact_at hD hδ hr he ha' hb' hreg.base
  have hl := hl'.trans (mul_le_mul_of_nonneg_right hC he.le)
  have hC₀ : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)).trans hl) he
  have hs := h.signs_at hD hn he he' hs₁ hs₂
  let C₁ := d.firstCost K D δ C / d.curvature
  let C₂ := d.secondCost K D δ + d.τ*K*C
  let Cₜ := D+K+K*C
  let Cᵥ := D+K*C/|g|
  change C+|C₁|+|C₂|+|Cₜ|+|Cᵥ| ≤ M at hM
  have h₁p := abs_nonneg C₁
  have h₂p := abs_nonneg C₂
  have hₜp := abs_nonneg Cₜ
  have hᵥp := abs_nonneg Cᵥ
  have hc : C ≤ M := by linarith
  have hc₁ : C₁ ≤ M := by linarith [le_abs_self C₁]
  have hc₂ : C₂ ≤ M := by linarith [le_abs_self C₂]
  have hcₜ : Cₜ ≤ M := by linarith [le_abs_self Cₜ]
  have hcᵥ : Cᵥ ≤ M := by linarith [le_abs_self Cᵥ]
  have hsign (b : ℝ) (hb : b ∈ Ioo (d.a₀-r) (d.a₀+r)) :=
    hs b (hreg.base.mem hb) (by rw [abs_le]; constructor <;> linarith only [hb.1,hb.2])
  have hcurv (t : ℝ) (ht : t ∈ Ioc (d.time ε - δ) T) (b : ℝ)
      (hb : b ∈ Ioo (d.a₀-r) (d.a₀+r)) :
      d.curvature/2 ≤ deriv (deriv (J t)) b ∧ deriv (deriv (J t)) b ≤ 3*d.curvature/2 := by
    rcases ht.2.eq_or_lt with rfl|hlt
    · exact (hsign b hb).1 _ _ hreg.base.top (hreg.terminal hb).2.1
    · exact (hsign b hb).1 _ _ (hreg.base.within ⟨ht.1.le,hlt⟩)
        (hreg.jets t ⟨ht.1,hlt⟩ b hb).second
  have hpos (b : ℝ) (hb : b ∈ Ioo (d.a₀-r) (d.a₀+r)) : 0 < deriv (deriv (J T)) b :=
    (half_pos d.curvature_pos).trans_le
      (hcurv T (right_mem_Ioc.mpr hreg.base.start) b hb).1
  have trunc := hbase.truncate_at hD hδ hr he ha' hb' hreg.base
  have hu := trunc.unique hpos
  have has := hreg.base.mem ha
  have hnear : |a-d.a₀| ≤ C*ε := by
    linarith only [hl, abs_nonneg (T - d.time ε),
      abs_nonneg (X T a - d.position ε)]
  obtain ⟨h₁,h₂,hv',ht,hode⟩ := hreg.terminal ha
  rw [hz'] at h₁
  rw [hz, zero_mul, add_zero] at ht hode
  have hneg : G T a * v T a < 0 :=
    neg_pos.mp ((half_pos (mul_pos he d.k_pos)).trans_le ((hsign a ha).2 _ ht).1)
  refine ⟨a,hcap,ha,hl.trans (mul_le_mul_of_nonneg_right hc he.le),
    (h.label_shift has he hreg.base.top hnear h₁).trans
      (mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _)), hz, hz',
    (h.curvature_error has hD he he' hreg.base.top hnear h₂).trans
      (mul_le_mul_of_nonneg_right hc₂ he.le), hpos a ha, hode, hneg,
    (h.time_error has hD he he' hnear ht).trans
      (mul_le_mul_of_nonneg_right hcₜ (sq_nonneg _)), right_ne_zero_of_mul hneg.ne,
    (h.wave_error has he hnear hg hv').trans
      (mul_le_mul_of_nonneg_right hcᵥ (sq_nonneg _)), ?_, ?_, hcurv, ?_⟩
  · apply strictConvexOn_of_deriv2_pos (convex_Icc _ _)
      (hreg.base.slice (right_mem_Icc.mpr hreg.base.start.le))
    rw [interior_Icc]
    exact hpos
  · exact fun b hb hbz => hu.unique ⟨hb,hbz⟩ ⟨Ioo_subset_Icc_self ha,hz⟩
  · exact fun t ht' b hb => (hsign b hb).2 _ (hreg.jets t ht' b hb).rate

end MHDFourCusp.Localization.Profile
end
#print axioms MHDFourCusp.Localization.Profile.endpoint_at
