import MHDFourCusp.TiltedMovingSoftSobolev
import MHDFourCusp.TiltedPowerDrift

/-!
# The final layer has integrable time derivatives

Only this last removal of the weights uses a lower bound for the
initial minimum. All constants may depend on the fixed amplitude
here, but are independent of the solution and the terminal cutoff.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
open Cusp Cusp.Cell Cusp.Chain Set Filter Topology MeasureTheory MaterialShrink
open scoped ContDiff

variable {D F κ : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq κ]
  {n N : ℕ} {m a r ρ K E X : ℝ}

theorem sobolev_cap (t : κ) (α : List κ) (len : α.length+2 ≤ n) :
    afterSobolev t α ≤ (2:ℝ)*n := by
  have count : (α.count t : ℝ) ≤ α.length := by exact_mod_cast List.count_le_length
  have order : (α.length:ℝ)+2 ≤ n := by exact_mod_cast len
  unfold afterSobolev Weights.b
  refine max_le (by positivity) ?_
  norm_num [Weights.s₀,Weights.sob,Weights.degree]
  linarith only [order,count,Nat.cast_nonneg (α := ℝ) α.length]

theorem final_weight (t : κ) (α : List κ) (len : α.length+2 ≤ n)
    (ha : a ∈ Ioc 0 1) (small : a*n ≤ 1/10)
    (hm : 0 < m) (mr : m ≤ r) (hr : r ≤ 1) (hp : 0 < ρ) (pr : ρ ≤ r) :
    ρ^((2:ℝ)*n) * m^((3:ℝ)/4) ≤ Real.sqrt m * (base a r m)^afterSobolev t α := by
  have wp := base_pos a (hm.trans_le mr) hm
  have cap := (upper ha.1.le hm mr).trans hr
  have rp := hp.trans_le pr
  have ml := mr.trans hr
  have first : ρ^((2:ℝ)*n) ≤ r^((1-a)*(2*n)) := by
    have p : (0:ℝ) ≤ 2*n := by positivity
    exact (Real.rpow_le_rpow hp.le pr p).trans
      (Real.rpow_le_rpow_of_exponent_ge rp hr
        (mul_le_of_le_one_left p (sub_le_self _ ha.1.le)))
  have second : m^((3:ℝ)/4) ≤ Real.sqrt m * m^(a*(2*n)) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hm]
    exact Real.rpow_le_rpow_of_exponent_ge hm ml (by linarith only [small])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge wp cap (sobolev_cap t α len)) (Real.sqrt_nonneg _))
  rw [base, Real.mul_rpow (Real.rpow_nonneg rp.le _) (Real.rpow_nonneg hm.le _),
    ← Real.rpow_mul rp.le,← Real.rpow_mul hm.le,mul_left_comm]
  exact mul_le_mul first second (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg rp.le _)

theorem remove_weight (t : κ) (α : List κ) (len : α.length+2 ≤ n)
    (ha : a ∈ Ioc 0 1) (small : a*n ≤ 1/10)
    (hm : 0 < m) (mr : m ≤ r) (hr : r ≤ 1) (hp : 0 < ρ) (pr : ρ ≤ r)
    (hx : 0 ≤ X) (cost : Real.sqrt m * ((base a r m)^afterSobolev t α * X) ≤ K) :
    X ≤ (K/ρ^((2:ℝ)*n)) * m^(-((3:ℝ)/4)) := by
  have pp := Real.rpow_pos_of_pos hp ((2:ℝ)*n)
  have mp := Real.rpow_pos_of_pos hm ((3:ℝ)/4)
  rw [Real.rpow_neg hm.le,← div_eq_mul_inv,div_div,le_div_iff₀ (mul_pos pp mp),mul_comm]
  exact (mul_le_mul_of_nonneg_right (final_weight t α len ha small hm mr hr hp pr) hx).trans
    ((mul_assoc _ _ _).le.trans cost)

theorem final_drift (e : κ → D) (t : κ) (β : List κ) (v : D)
    (f : D → F) (S : F →L[ℝ] F)
    {μ : ℝ → ℝ} {a b c s u : ℝ}
    (hn : 0 < n) (hN : n ≤ N) (small : level N n*n ≤ 1/10) (len : β.length+3 ≤ n)
    (clock : Time.Clock μ a b c)
    (hg : ∀ l ∈ Icc a b, ∃ g : D → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 (l • e t + v)] f)
    (hp : 0 < ρ) (pr : ρ ≤ μ a) (hk : 0 ≤ K)
    (sob : ∀ l ∈ Icc a b,
      Real.sqrt (μ l) * (base (level N n) (μ a) (μ l) ^ afterSobolev t (β++[t]) *
        ‖S (Cusp.Chain.mixed e (β++[t]) f (l • e t + v))‖) ≤ K)
    (hs : a ≤ s) (hsu : s ≤ u) (hu : u ≤ b) :
    ‖S (Cusp.Chain.mixed e β f (u • e t + v)) - S (Cusp.Chain.mixed e β f (s • e t + v))‖ ≤
      (4 * (K/ρ^((2:ℝ)*n))/c) * μ s^((1:ℝ)/4) := by
  let C := K/ρ^((2:ℝ)*n)
  let path := fun l : ℝ => S (Cusp.Chain.mixed e β f (l • e t + v))
  have hc := clock.restrict hs hsu hu
  have hC : 0 ≤ C := by unfold C; positivity
  have d (l) (hl : l ∈ Icc s u) :
      HasDerivAt path (S (Cusp.Chain.mixed e (β++[t]) f (l • e t + v))) l :=
    path_deriv e t β f S v l (hg l ⟨hs.trans hl.1,hl.2.trans hu⟩)
  have cont : ContinuousOn path (Icc s u) :=
    fun l hl => (d _ hl).continuousAt.continuousWithinAt
  have diff (l) (hl : l ∈ Ico s u) :
      ∃ z, HasDerivWithinAt path z (Ici l) l ∧ ‖z‖ ≤ C * μ l ^ (-((3:ℝ)/4)) := by
    have h' : l ∈ Icc a b := ⟨hs.trans hl.1,hl.2.le.trans hu⟩
    refine ⟨_,(d _ (Ico_subset_Icc_self hl)).hasDerivWithinAt,?_⟩
    exact remove_weight t (β++[t]) (by simp only [List.length_append,List.length_singleton]; omega)
      (level_mem hn hN) small (clock.pos _ h') (Closing.fall clock h') clock.initial hp pr
      (norm_nonneg _) (sob l h')
  have h := power_drift hc hC (by norm_num : (3:ℝ)/4 < 1) cont diff
  have cp := clock.rate
  have mp := hc.pos u (right_mem_Icc.mpr hsu)
  unfold Time.potential at h
  rw [show 1-(3:ℝ)/4 = 1/4 by norm_num] at h
  exact (h.trans (sub_le_self _ (by positivity))).trans_eq (by unfold C; ring)

#print axioms final_weight
#print axioms remove_weight
#print axioms final_drift
end MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
end

