import MHDFourCusp.MaterialC1Variation

/-!
# Solenoidal induction on the whole C¹ development

The initial trace condition propagates all the way to an arbitrary
point of a past-complete Cauchy domain. No common slab, uniform
lifespan, bound at infinity or second derivative of a solution is
required. The evolution part of the PDE suffices.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8100
noncomputable section
namespace MHDFourCusp.MHD.MaterialPath

open Cusp Cusp.FullBoundary Cusp.Cartesian Filter Set Topology
open Divergence Divergence.Average

private theorem vanish {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) {q : ℝ → ℝ}
    (cont : ContinuousOn q (Icc 0 T)) (base : q 0 = 0)
    (variation : ∀ a b Q, 0 ≤ a → a < b → b ≤ T →
      (∀ t ∈ Icc a b, |q t| ≤ Q) → |q b-q a| ≤ L*Q*(b-a)) :
    q T = 0 := by
  have step (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
      (hsmall : L*(b-a) < 1) (ini : q a = 0) : q b = 0 := by
    have hc := cont.abs.mono (Icc_subset_Icc ha hb)
    obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
    have at_s : q s = 0 := by
      rcases hs.1.eq_or_lt with e|lt
      · exact e ▸ ini
      by_contra ne
      have v := variation a s |q s| ha lt (hs.2.trans hb)
        (fun t ht => hm ⟨ht.1,ht.2.trans hs.2⟩)
      rw [ini,sub_zero,mul_assoc,mul_comm |q s|,← mul_assoc] at v
      have hlt := (mul_le_mul_of_nonneg_left (sub_le_sub hs.2 (le_refl a)) hL).trans_lt hsmall
      exact (not_lt_of_ge v) (mul_lt_of_lt_one_left (abs_pos.mpr ne) hlt)
    have bound : |q b| ≤ |q s| := hm (right_mem_Icc.mpr hab.le)
    rw [at_s,abs_zero] at bound
    exact abs_nonpos_iff.mp bound
  let δ := 1/(L+1)
  have pos : 0 < δ := by unfold δ; positivity
  have size : L*δ < 1 := by
    rw [show L*δ = L/(L+1) by unfold δ; ring]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have many (n : ℕ) : ∀ y ∈ Icc 0 T, y ≤ n*δ → q y = 0 := by
    induction n with
    | zero =>
      intro y hy h
      rw [Nat.cast_zero,zero_mul] at h
      exact (le_antisymm h hy.1).symm ▸ base
    | succ n ih =>
      intro y hy h
      rcases le_or_gt y (n*δ) with hy'|lt
      · exact ih y hy hy'
      have h₀ : 0 ≤ (n : ℝ)*δ := by positivity
      have h₁ := lt.le.trans hy.2
      apply step (n*δ) y h₀ lt hy.2 _ (ih _ ⟨h₀,h₁⟩ le_rfl)
      rw [Nat.cast_succ,add_mul,one_mul] at h
      exact (mul_le_mul_of_nonneg_left (by linarith : y-n*δ ≤ δ) hL).trans_lt size
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  exact many n T (right_mem_Icc.mpr hT) ((div_lt_iff₀ pos).mp hn).le

variable {W : Set State} {g : Cauchy.Datum} (d : Development (Cauchy.problem W g))

/-- Propagation for an arbitrary classical development in the original
regularity class, including the one-sided initial jet. -/
theorem constraint_C1 (hw : W ⊆ Ω) (h₀ : ∀ z, datumDiv (datum g) z = 0) :
    ∀ x ∈ d.dom, physicalDiv d x = 0 := by
  intro x hx
  obtain ⟨γ,h⟩ := exists_path d hx
  obtain ⟨C,hC,H⟩ := h.jet_bound
  have ht : 0 ≤ time 2 x := d.nonneg hx
  have ini : (physicalDiv d ∘ γ) 0 = 0 := by
    rw [Function.comp_apply,initial_at d (h.clock _ (left_mem_Icc.mpr ht)),h₀]
  have he := vanish ht (mul_nonneg fee_nonneg hC.le) ((physicalDiv_cont d).comp h.cont h.live) ini
    (fun a b Q ha hab hb hQ => h.variation hw hC H ha hab hb hQ)
  simpa only [Function.comp_apply,h.stop] using he

theorem physical_C1 (hw : W ⊆ Ω) (h₀ : ∀ z, datumDiv (datum g) z = 0) :
    ∀ x ∈ d.dom, physicalDiv d x = 0 ∧ (0 < time 2 x →
      ContDiffAt ℝ 1 d.sol x ∧ SolvesAt d.sol x ∧ divB d.sol x = 0 ∧
      (∀ k, physical (d.sol x) (fderiv ℝ d.sol x dt) (Divergence.spatial d.sol x) k = 0) ∧
      (∀ i : Fin 3, D dt (field d.sol (mag i)) x + fluxDiv d.sol i x = 0)) := by
  intro x hx
  have h := constraint_C1 d hw h₀ x hx
  refine ⟨h,fun ht => ?_⟩
  have reg := (d.smooth x hx).contDiffAt (world_nhds ht)
  have sol := (solves_near d hw hx ht).self_of_nhds
  have div := (physicalDiv_eq d hx ht).symm.trans h
  refine ⟨reg,sol,div,physical_at sol,fun i => ?_⟩
  simpa only [div,mul_zero,add_zero] using induction_conservative (reg.differentiableAt le_rfl) sol i

theorem constraint_from_perturbation_C1 {ε : ℝ} {ξ : Cauchy.Datum}
    (d₀ : Development (Cauchy.problem W (Cauchy.initial ε ξ)))
    (hw : W ⊆ Ω) (hξ : ∀ z, datumDiv (datum ξ) z = 0) :
    ∀ x ∈ d₀.dom, physicalDiv d₀ x = 0 :=
  constraint_C1 d₀ hw (fun z => (initial_divergence_eq d₀ z).trans (hξ z))

end MHDFourCusp.MHD.MaterialPath
end
#print axioms MHDFourCusp.MHD.MaterialPath.constraint_C1
#print axioms MHDFourCusp.MHD.MaterialPath.physical_C1
#print axioms MHDFourCusp.MHD.MaterialPath.constraint_from_perturbation_C1
