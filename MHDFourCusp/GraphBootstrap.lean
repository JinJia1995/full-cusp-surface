import MHDFourCusp.PrefixBound

/-!
# Removing the low order bootstrap from the regular comparison

An attained solution has no a priori smallness assumption. The
initial norm is computed from the spatial trace alone. The power
in the smallness requirement is chosen after the desired gain.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D A L s : ℝ} {p q N : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field}

theorem absorb (A : ℝ) (ha : 0 ≤ A) (p q : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ E : ℝ, E ≤ ε^(2*(q+p+1)) →
      A*(ε^p)⁻¹*E ≤ (ε^q/2)^2 := by
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), A*ε < 1/4 := by
    apply (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
    norm_num
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds h,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε he hh hs E hE
  have he' : 0 < ε := he
  have hs' : ε ≤ 1 := le_of_lt hs
  · apply le_trans (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ A*(ε^p)⁻¹))
    have h₀ : 2*q+1+p ≤ 2*(q+p+1) := by omega
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one he'.le hs' h₀) (by positivity : 0 ≤ A*(ε^p)⁻¹))
    rw [pow_add,pow_succ,Nat.mul_comm 2 q,pow_mul]
    calc
      _ = A*ε*(ε^q)^2 := by field_simp; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hh.le (sq_nonneg (ε^q))]


theorem close_low (hN : 6 ≤ N) (he : 0 < ε) (hs : ε ≤ 1) (hq : 2 ≤ q)
    (h : Regular T U ε) (hi : Interior ε T R) (hr : ContDiff ℝ ∞ R)
    (b : Attained N R θ V (planeLift U)) (hp : Pointwise N ε A p T U)
    (h0 : IntegrableOn (squares R 0 (raw N (V-planeLift U))) cylinder)
    (hb : 64*energy R 0 (raw N (V-planeLift U)) ≤ (ε^q/2)^2)
    (hc : A*(ε^p)⁻¹*energy R 0 (raw N (V-planeLift U)) ≤ (ε^q/2)^2) :
    Higher N ε R θ V (planeLift U) ∧
      ∀ s ∈ Icc 0 θ, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
        ‖spaceJet α (V-planeLift U) (push R (event s z))‖ ≤ ε^q/2 := by
  have ha : 0 < ε^2 := pow_pos he _
  have small : ε^q/2 ≤ ε^2/2 := by
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one he.le hs hq) zero_le_two
  have hs₀ := left_mem_Icc.mpr b.time.1
  have smooth : ∀ z ∈ cylinder, ContDiffAt ℝ ∞ (V-planeLift U) (push R (event 0 z)) :=
    fun z hz => (b.regular 0 hs₀ z hz).sub (ref_smooth he h hi b.time 0 hs₀ z hz)
  have init : Low N (ε^2) R 0 (V-planeLift U) := by
    intro t ht z hz k hk α
    have ht' := le_antisymm ht.2 ht.1
    subst t
    have hv := initial_sup hr (b.periods.sub (plane_periodic U)) smooth h0
      (by omega : k+3 ≤ N) α z
    exact (le_of_sq_le_sq (hv.trans hb) (by positivity)).trans (small.trans (half_le_self ha.le))
  have improve (s) (hs' : s ∈ Icc 0 θ) (hl : Low N (ε^2) R s (V-planeLift U)) :
      Low N (ε^2/2) R s (V-planeLift U) := by
    have u := b.higher hN he hs hs' hl
    intro t ht z hz k hk α
    have hv := hp hi hr u h0 t ht k (by omega) α z
    exact (le_of_sq_le_sq (hv.trans hc) (by positivity)).trans small
  have hi' := propagate_low ha b.time.1 b.variation init improve
  have u := b.higher hN he hs (right_mem_Icc.mpr b.time.1) hi'
  exact ⟨u,fun t ht k hk α z =>
    le_of_sq_le_sq ((hp hi hr u h0 t ht k hk α z).trans hc) (by positivity)⟩

structure Compared (N q : ℕ) (ε F : ℝ) (p : ℕ) (R : ℝ → ℝ) (θ : ℝ) (W : Field) : Prop where
  integral : ∀ s ∈ Icc 0 θ, IntegrableOn (squares R s (raw N W)) cylinder
  bound : ∀ s ∈ Icc 0 θ,
    energy R s (raw N W) ≤ F*(ε^p)⁻¹*datumEnergy N (initial W)
  small : ∀ s ∈ Icc 0 θ, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
    ‖spaceJet α W (push R (event s z))‖ ≤ ε^q/2

def Stability (N q : ℕ) (ε F : ℝ) (p P : ℕ) (T : ℝ → ℝ) (U : PlaneRays.Profile) :=
  ∀ {R θ V}, Interior ε T R → ContDiff ℝ ∞ R → Attained N R θ V (planeLift U) →
    IntegrableOn (datumDensity N (initial (V-planeLift U))) cylinder →
    datumEnergy N (initial (V-planeLift U)) ≤ ε^(2*P) →
      Compared N q ε F p R θ (V-planeLift U)

/-- No smallness of the evolving solution is assumed. -/
theorem regular_stability (hN : 6 ≤ N) (hq : 2 ≤ q) (hr : 0 < r) :
    ∃ (F : ℝ) (p P : ℕ), 0 < F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x → Stability N q ε F p P T U := by
  obtain ⟨A,l,hA,ha⟩ := pointwise N hr
  obtain ⟨F,p,hF,hf⟩ := high_energy N hr
  refine ⟨F,p,q+l+1,hF,?_⟩
  filter_upwards [ha,hf,absorb A hA.le l q,absorb 64 (by norm_num) 0 q,
    self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε a₁ f₁ h₁ h₂ he hs D C T U τ a x g R θ V hi hR b hI hE
  have he' : 0 < ε := he
  have hs' : ε ≤ 1 := le_of_lt hs
  have h := g.formation.regular
  let W := V - planeLift U
  have hd := b.periods.sub (plane_periodic U)
  have h₀ := left_mem_Icc.mpr b.time.1
  have hw : ∀ z ∈ cylinder, ContDiffAt ℝ ∞ W (push R (event 0 z)) :=
    fun z hz => (b.regular 0 h₀ z hz).sub (ref_smooth he' h hi b.time 0 h₀ z hz)
  have hD := initial_density hR hd hw N
  have hh : energy R 0 (raw N W) = datumEnergy N (initial W) :=
    congrArg (fun f : Space → ℝ => ∫ z in cylinder, f z) hD
  have hI₀ : IntegrableOn (squares R 0 (raw N W)) cylinder := hD.symm ▸ hI
  have hm := h₂ _ (hE.trans (pow_le_pow_of_le_one he'.le hs' (by omega)))
  rw [pow_zero,inv_one,mul_one] at hm
  obtain ⟨hb,sm⟩ := close_low hN he' hs' hq h hi hR b (a₁ g) hI₀
    (by rw [hh]; exact hm) (by rw [hh]; exact h₁ _ hE)
  refine ⟨fun s hs => (f₁ g hi (hb.restrict hs) hI₀).1,?_,sm⟩
  intro s hs
  rw [← hh]
  exact (f₁ g hi (hb.restrict hs) hI₀).2

end MHDFourCusp.MHD.CartesianEnergy
end
