import MHDFourCusp.TiltedMovingSoftSobolev

/-!
# Recovering the low normalized jets from the preceding layer

At a fixed endpoint s the derivative weight of the lower layer at s
is constant on the path of integration. It is paid by the preceding
layer at every earlier time, even after two spatial derivatives and
one time derivative. The remaining inverse square root is integrated
against the actual clock.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500

noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
open Cusp Cusp.Cell Cusp.Chain Set Filter Topology MeasureTheory MaterialShrink
open scoped ContDiff

variable {D F κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq κ]
  {s₀ s₁ c ε K : ℝ} {m : ℝ → ℝ} {n N : ℕ}

theorem same_endpoint (t : κ) (β : List κ) (hlen : β.length+3 ≤ n+1)
    (hn : 0 < n) (hN : n+1 ≤ N)
    (h : Time.Clock m s₀ s₁ c) {u s : ℝ} (hu : u ∈ Icc s₀ s) (hs : s ≤ s₁) :
    base (level N n) (m s₀) (m s) ^ MaterialShrink.low t β ≤
      base (level N (n+1)) (m s₀) (m u) ^ afterSobolev t (β++[t]) := by
  have hu' : u ∈ Icc s₀ s₁ := ⟨hu.1,hu.2.trans hs⟩
  have hs' : s ∈ Icc s₀ s₁ := ⟨hu.1.trans hu.2,hs⟩
  have anti : m s ≤ m u :=
    Closing.fall (h.restrict hu.1 hu.2 hs) (right_mem_Icc.mpr hu.2)
  have ha := (level_mem hn (by omega : n ≤ N)).1
  have hp := h.pos s₀ (left_mem_Icc.mpr h.ordered)
  refine le_trans ?_ (low_transfer t β hlen hn hN (h.pos _ hu')
    (Closing.fall h hu') h.initial)
  exact Real.rpow_le_rpow (base_pos _ hp (h.pos _ hs')).le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h.pos _ hs').le anti ha.le)
      (Real.rpow_nonneg hp.le _)) (le_max_left _ _)

theorem weighted_drift (e : κ → D) (t : κ) (β : List κ) (v : D)
    (f : D → F) (S T : F →L[ℝ] F)
    (hn : 0 < n) (hN : n+1 ≤ N) (hlen : β.length+3 ≤ n+1)
    (he : 0 < ε) (h : Time.Clock m s₀ s₁ c)
    (hS : ∀ w, ε*‖w‖ ≤ ‖S w‖) (hT : ∀ w, ε*‖T w‖ ≤ ‖w‖)
    (hg : ∀ u ∈ Icc s₀ s₁, ∃ g : D → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 (u • e t + v)] f)
    (hk : 0 ≤ K) (price : (2*K/c) * Real.sqrt (m s₀) ≤ ε*ε^5)
    (sob : ∀ u ∈ Icc s₀ s₁,
      Real.sqrt (m u) * (base (level N (n+1)) (m s₀) (m u) ^ afterSobolev t (β++[t]) *
        ‖S (Cusp.Chain.mixed e (β++[t]) f (u • e t + v))‖) ≤ K)
    {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    base (level N n) (m s₀) (m s) ^ MaterialShrink.low t β *
      ‖T (Cusp.Chain.mixed e β f (s • e t + v)) - T (Cusp.Chain.mixed e β f (s₀ • e t + v))‖ ≤ ε^4 := by
  let a := base (level N n) (m s₀) (m s) ^ MaterialShrink.low t β
  have ha : 0 ≤ a := Real.rpow_nonneg
    (base_pos _ (h.pos _ (left_mem_Icc.mpr h.ordered)) (h.pos _ hs)).le _
  let X := a • S
  let path := fun u : ℝ => X (Cusp.Chain.mixed e β f (u • e t + v))
  have hc := h.restrict le_rfl hs.1 hs.2
  have d (u) (hu : u ∈ Icc s₀ s) :
      HasDerivAt path (X (Cusp.Chain.mixed e (β++[t]) f (u • e t + v))) u :=
    path_deriv e t β f X v u (hg u ⟨hu.1,hu.2.trans hs.2⟩)
  have cont : ContinuousOn path (Icc s₀ s) :=
    fun u hu => (d _ hu).continuousAt.continuousWithinAt
  have norm (w : F) : ‖X w‖ = a * ‖S w‖ := by
    change ‖a • S w‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  have deriv (u) (hu : u ∈ Ico s₀ s) :
      ∃ z, HasDerivWithinAt path z (Ici u) u ∧ ‖z‖ ≤ K / Real.sqrt (m u) := by
    have hu' := Ico_subset_Icc_self hu
    refine ⟨_,(d _ hu').hasDerivWithinAt,?_⟩
    rw [norm,le_div_iff₀ (Real.sqrt_pos.mpr (hc.pos u hu')),mul_comm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (same_endpoint t β hlen hn hN h hu' hs.2) (norm_nonneg _)) (Real.sqrt_nonneg _)).trans
        (sob u ⟨hu.1,hu.2.le.trans hs.2⟩)
  have hit := (hc.point_div hk cont deriv le_rfl hs.1 le_rfl).trans
    ((mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
      (div_nonneg (by positivity) h.rate.le)).trans price)
  let w := Cusp.Chain.mixed e β f (s • e t + v) - Cusp.Chain.mixed e β f (s₀ • e t + v)
  have raw : a * ‖S w‖ ≤ ε * ε^5 := by
    rw [← norm]
    unfold w
    rw [map_sub]
    exact hit
  rw [← map_sub]
  change a * ‖T w‖ ≤ _
  apply le_of_mul_le_mul_left _ he
  apply le_of_mul_le_mul_left _ he
  calc
    _ = a * (ε*(ε*‖T w‖)) := by ring
    _ ≤ a * ‖S w‖ :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hT _) he.le).trans (hS _)) ha
    _ ≤ _ := raw.trans_eq (by ring)

#print axioms same_endpoint
#print axioms weighted_drift
end MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
end

