import MHDFourCusp.TiltedActiveRateImprovement

/-! A later active label has small entrance spacing at that same
label, because the normal derivative of the position is a raw word
on both cuts. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter
open PressureRows (Chart D db dy Axis)
open Divergence (dt)
open scoped ContDiff Topology

theorem raw_entry_spacing_from_drift (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x x₀ : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (G : ∀ y ∈ ({x₀,x} : Set Point),
      ContDiffAt ℝ 2 g y ∧ D dt g y = 0 ∧ (∀ᶠ w in 𝓝 y, D db g w = 0) ∧ g y ≠ 0)
    (Q₀ : q.Valid (affineClock t d₀ g x₀)) (Q : q.Valid (affineClock t d₀ g x))
    (hS₀ : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x₀)
    (hS : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hX₀ : ContDiffAt ℝ ∞ (q.Φ ∘ affineClock t d₀ g) x₀)
    (hX : ContDiffAt ℝ ∞ (q.Φ ∘ affineClock t d₀ g) x)
    {δ : ℝ}
    (h : let F := affineClock t d₀ g
      ‖jet [some 0] (primalTrace q F) x-jet [some 0] (primalTrace q F) x₀‖ ≤ δ) :
    q.J (affineClock t d₀ g x₀) ≤ q.J (affineClock t d₀ g x)+δ := by
  obtain ⟨hg,h0,hgb,hn⟩ := G x (by simp)
  obtain ⟨hg₀,h00,hgb₀,hn₀⟩ := G x₀ (by simp)
  have hj := (native_raw_words_on_clock t d₀ g x q.Φ ht hb hy hg h0 hgb hn Q.graph).1
  have hj₀ := (native_raw_words_on_clock t d₀ g x₀ q.Φ ht hb hy hg₀ h00 hgb₀ hn₀ Q₀.graph).1
  have hh := (raw_primal_component_increments q (affineClock t d₀ g) [some 0] x x₀
    hS hS₀ hX hX₀).2.trans h
  change ‖D db (q.Φ ∘ affineClock t d₀ g) x-D db (q.Φ ∘ affineClock t d₀ g) x₀‖ ≤ δ at hh
  change q.J (affineClock t d₀ g x) = D db (q.Φ ∘ affineClock t d₀ g) x at hj
  change q.J (affineClock t d₀ g x₀) = D db (q.Φ ∘ affineClock t d₀ g) x₀ at hj₀
  rw [← hj,← hj₀,Real.norm_eq_abs] at hh
  linarith only [neg_abs_le (q.J (affineClock t d₀ g x)-q.J (affineClock t d₀ g x₀)),hh]

theorem entry_spacing_scale {m : ℝ → ℝ} {a b c s E₀ α ε c₀ H C j j₀ : ℝ}
    (w : Time.Clock m a b c) (hs : s ∈ Icc a b) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hc₀ : 0 < c₀) (hc : c₀*ε ≤ c) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hα : α < 2) (hm : m a ≤ H*ε^50) (hj : j ≤ H*ε^50)
    (hJ₀ : j₀ ≤ j+rawDriftBudget m a s c E₀ α C) :
    j₀ ≤ (H+(C*Real.sqrt E₀*H)/(c₀*(1-α/2)))*ε^48 := by
  have hD : 0 < 1-α/2 := by linarith only [hα]
  have hraw := raw_drift_budget_le m a s c E₀ α C hC hα w.rate
    (w.pos a (left_mem_Icc.mpr w.ordered)) (w.pos s hs)
  have hsmall : ε^49 ≤ ε^48 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg he.le _) he₁
  have hsmall' : ε^50 ≤ ε^48 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg he.le _) he₁).trans hsmall
  have hraw' : rawDriftBudget m a s c E₀ α C ≤
      (C*Real.sqrt E₀*H)/(c₀*(1-α/2))*ε^48 := by
    calc
      _ ≤ C*Real.sqrt E₀*(m a)/(c*(1-α/2)) := hraw
      _ ≤ C*Real.sqrt E₀*(H*ε^50)/((c₀*ε)*(1-α/2)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (mul_pos hc₀ he) hD)
          (mul_le_mul_of_nonneg_right hc hD.le) |>.trans' (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm (by positivity)) (mul_pos w.rate hD).le)
      _ = (C*Real.sqrt E₀*H)/(c₀*(1-α/2))*ε^49 := by
        have hD' : 2-α ≠ 0 := ne_of_gt (by linarith only [hα])
        field_simp [hc₀.ne',he.ne',hD.ne',hD']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (by positivity)
  exact (hJ₀.trans (add_le_add (hj.trans (mul_le_mul_of_nonneg_left hsmall' hH)) hraw')).trans_eq
    (by ring)

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_entry_spacing_from_drift
#print axioms MHDFourCusp.MHD.PressureWord.Top.entry_spacing_scale
