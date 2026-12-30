import MHDFourCusp.TiltedMaterialShrinkJet
import MHDFourCusp.TiltedMaterialShrinkScale

/-!
# Drift and the normalized window on a shrinking prefix

The constants in the conclusion need only the entrance allowance. The
energy, rate, parent and relative width affect the amplitude threshold,
not the window. The clock, order, two linear maps and child are selected
after that threshold. S is the scaling in the energy; T is the linear
normalization of a state jet.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section
namespace MHDFourCusp.MaterialShrink
open Cusp Cusp.Cell Cusp.Chain Set Filter Topology MeasureTheory
open scoped ContDiff

variable {D F κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem path_deriv (e : κ → D) (t : κ) (β : List κ) (f : D → F)
    (S : F →L[ℝ] F) (v : D) (s : ℝ)
    (hgerm : ∃ g : D → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 (s • e t + v)] f) :
    HasDerivAt (fun u : ℝ => S (mixed e β f (u • e t + v)))
      (S (mixed e (β++[t]) f (s • e t + v))) s := by
  obtain ⟨g,hg,heq⟩ := hgerm
  have hf : ContDiffAt ℝ ∞ (mixed e β f) (s • e t + v) :=
    (Composition.smooth e β hg).contDiffAt.congr_of_eventuallyEq
      (Germ.mixed_eventuallyEq e β heq).symm
  have ht : HasDerivAt (fun u : ℝ => u • e t + v) (e t) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (e t)).add_const v
  rw [Embedding.mixed_append]
  exact S.hasFDerivAt.comp_hasDerivAt s
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s ht)

variable [Fintype κ] [DecidableEq κ] [CompleteSpace F]

/-- Simultaneous drift, normalized drift and half-order bounds. In
particular the bounds do not require any lower bound on m at the final
time other than positivity, nor a lower bound on the length of time. -/
theorem window (A B : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin 3 → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i))
    (E H c₀ Δ P B₀ : ℝ) (hH : 0 ≤ H) (hc₀ : 0 < c₀)
    (hd : 0 < Δ) (hp : 0 < P) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ a b : Strip.Point 2, Icc a b ⊆ Icc A B → (∀ i, a i < b i) →
      Δ*ε^2 ≤ b 0 - a 0 → P ≤ (b 1 - a 1) * (b 2 - a 2) →
    ∀ (s₀ s₁ c : ℝ) (m : ℝ → ℝ) (N : ℕ) (f : D → F) (S T : F →L[ℝ] F),
      ε ≤ 1 → c₀*ε ≤ c → 16 ≤ N → m s₀ ≤ H*ε^50 → Time.Clock m s₀ s₁ c →
      (∀ w, ε * ‖w‖ ≤ ‖S w‖) → (∀ w, ε * ‖T w‖ ≤ ‖w‖) →
      (∀ s ∈ Icc s₀ s₁, ∃ g : D → F, ContDiff ℝ ∞ g ∧
        ∀ y : Icc a b, g =ᶠ[𝓝 (s • e t + L y.val)] f) →
      (∀ s ∈ Icc s₀ s₁, Mass a b L e t (s • e t) f S (m s) E N) →
      (∀ y : Icc a b, ∀ β : List κ, β.length ≤ 13 →
        ‖T (mixed e β f (s₀ • e t + L y.val))‖ ≤ B₀) →
      ∀ s ∈ Icc s₀ s₁, ∀ y : Icc a b, ∀ β : List κ,
        let w := mixed e β f (s • e t + L y.val)
        let w₀ := mixed e β f (s₀ • e t + L y.val)
        (β.length ≤ 13 → ‖w - w₀‖ ≤ ε^5 ∧ ‖T w - T w₀‖ ≤ ε^4) ∧
        (2*β.length ≤ N+1 → (m s) ^ low t β * ‖T w‖ ≤ B₀+1) := by
  obtain ⟨C,hC,hsob⟩ := jet_sobolev (F := F) A B L e t p hspace hL
  have hδ : 0 < Real.sqrt (Δ*P) := Real.sqrt_pos.mpr (mul_pos hd hp)
  filter_upwards [self_mem_nhdsWithin,small_scales (E := E) hC hδ hH hc₀] with ε he hscale
  change 0 < ε at he
  intro a b hsub hab hw ht s₀ s₁ c m N f S T he₁ hc hN hcap hclock hS hT hgerm hmass hinit
  let W := Real.sqrt ((cellVolume a b).real univ)
  let K := C*Real.sqrt E / W
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hW : Real.sqrt (Δ*P)*ε ≤ W :=
    sqrt_mass_lower (fun i => (hab i).le) he.le hd.le hp.le hw ht
  have hstart : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl,hclock.ordered⟩
  have hprice := (hscale W c (m s₀) hW hc (hclock.pos _ hstart).le hcap).1
  have cut (u : ℝ) (hu : u ∈ Icc s₀ s₁) :=
    hsob a b hsub hab (u • e t) f S (m u) E N (hclock.pos u hu)
      (Hierarchy.clock_le_one hclock hu) (hgerm u hu) (hmass u hu)
  intro s hs y β w w₀
  have drift (hl : β.length ≤ 13) : ‖w - w₀‖ ≤ ε^5 ∧ ‖T w - T w₀‖ ≤ ε^4 := by
    let path := fun u : ℝ => S (mixed e β f (u • e t + L y.val))
    have deriv (u : ℝ) (hu : u ∈ Icc s₀ s₁) :
        HasDerivAt path (S (mixed e (β++[t]) f (u • e t + L y.val))) u := by
      obtain ⟨g,hg,hEq⟩ := hgerm u hu
      exact path_deriv e t β f S (L y.val) u ⟨g,hg,hEq y⟩
    have hpath : ContinuousOn path (Icc s₀ s₁) :=
      fun u hu => (deriv u hu).continuousAt.continuousWithinAt
    have hder (u : ℝ) (hu : u ∈ Ico s₀ s₁) :
        ∃ d, HasDerivWithinAt path d (Ici u) u ∧ ‖d‖ ≤ K / Real.sqrt (m u) := by
      have hu' := Ico_subset_Icc_self hu
      refine ⟨_,(deriv u hu').hasDerivWithinAt,?_⟩
      have hlen : (β++[t]).length ≤ 14 := by simp only [List.length_append,List.length_singleton]; omega
      have hh := cut u hu' (β++[t]) (by simp) (by omega) y
      rw [afterSobolev_zero t _ hlen,Real.rpow_zero,one_mul] at hh
      exact (le_div_iff₀ (Real.sqrt_pos.mpr (hclock.pos u hu'))).mpr
        ((mul_comm _ _).le.trans hh)
    have hstep := hclock.point_div hK hpath hder le_rfl hs.1 hs.2
    change ‖S w - S w₀‖ ≤ _ at hstep
    rw [← map_sub] at hstep
    have hraw : ‖w - w₀‖ ≤ ε^5 := by
      apply le_of_mul_le_mul_left _ he
      exact ((hS _).trans hstep).trans
        ((mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
          (div_nonneg (by positivity) hclock.rate.le)).trans hprice)
    refine ⟨hraw,?_⟩
    rw [← map_sub]
    apply le_of_mul_le_mul_left _ he
    exact ((hT _).trans hraw).trans_eq (by ring)
  refine ⟨drift,?_⟩
  intro hβN
  have hm := hclock.pos s hs
  have hm₁ := Hierarchy.clock_le_one hclock hs
  by_cases hβ : 14 ≤ β.length
  · have hmon : m s ≤ m s₀ := by
      apply Time.nonincrease hs.1 (hclock.cont.mono (Icc_subset_Icc_right hs.2))
      intro u hu
      obtain ⟨d,hd',hle⟩ := hclock.falls u ⟨hu.1,lt_of_lt_of_le hu.2 hs.2⟩
      exact ⟨d,hd',hle.trans (neg_nonpos.mpr hclock.rate.le)⟩
    have hconv : (ε*ε)*‖T w‖ ≤ ‖S w‖ := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hT w) he.le).trans (hS w)
    exact (high_jet_le_one hm hm₁ he (norm_nonneg _) hconv (low_reserve t β hβ)
      (cut s hs β (by omega) (by omega) y)
      (hscale W c (m s) hW hc hm.le (hmon.trans hcap)).2).trans
        (le_add_of_nonneg_left hB₀)
  · have hl : β.length ≤ 13 := by omega
    have hinc := (drift hl).2.trans (pow_le_one₀ he.le he₁)
    have hnow : ‖T w‖ ≤ B₀+1 :=
      (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans hinc)).trans
        (add_le_add (hinit y β hl) le_rfl)
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.rpow_le_one hm.le hm₁ (le_max_left 0 _ : 0 ≤ low t β))).trans hnow

end MHDFourCusp.MaterialShrink
end

#print axioms MHDFourCusp.MaterialShrink.window
