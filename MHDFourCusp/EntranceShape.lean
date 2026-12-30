import MHDFourCusp.EntranceGluing

/-!
# Two-sided spacing in the perturbed label

The error in the label must be smaller than the square root of the
last spacing. The last reference spacing has size ε⁵¹. A loss of
one power in reading the pressure and a requested gain q ≥ 28 leave
a uniform bound ε²⁶/2 for the displacement.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}

structure Threshold (ε ρ ζ : ℝ) : Prop where
  positive : 0 < ε
  small : ε ≤ 1
  labels : ε^26 < ρ
  row : ∀ i, rowCost i * ε < 1
  chart : ∀ i, price i ρ * ε < ζ

theorem threshold (hρ : 0 < ρ) (hζ : 0 < ζ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Threshold ε ρ ζ := by
  have h₁ : ∀ᶠ ε in 𝓝 (0:ℝ), ε^26 < ρ :=
    (continuousAt_id.pow 26).eventually_lt continuousAt_const (by simpa using hρ)
  have h₂ : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, rowCost i * ε < 1 :=
    eventually_all.mpr fun i => (continuousAt_const.mul continuousAt_id).eventually_lt
      continuousAt_const (by norm_num)
  have h₃ : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, price i ρ * ε < ζ :=
    eventually_all.mpr fun i => (continuousAt_const.mul continuousAt_id).eventually_lt
      continuousAt_const (by simpa using hζ)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,eventually_nhdsWithin_of_eventually_nhds
    (h₁.and (h₂.and h₃))] with ε h k
  exact ⟨h.1,h.2,k.1,k.2.1,k.2.2⟩

theorem Threshold.error (h : Threshold ε ρ ζ) (hq : 28 ≤ q) (i : Family) :
    rowCost i / ε * (ε^q/2) ≤ ε^26/2 := by
  have he := h.positive
  have h₁ := pow_le_pow_of_le_one he.le h.small hq
  have h₂ : 0 ≤ rowCost i := norm_nonneg _
  calc
    _ ≤ rowCost i / ε * (ε^28/2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁]) (by positivity)
    _ = (rowCost i * ε) * (ε^26/2) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (h.row i).le

theorem label_compare (h : Threshold ε ρ ζ) (hs : s ∈ Times ε τ i)
    (hb : |b-l| ≤ ε^26/2) :
    ε*(τ i-s)+l^2 ≤ 3*(ε*(τ i-s)+b^2) ∧
    ε*(τ i-s)+b^2 ≤ 3*(ε*(τ i-s)+l^2) := by
  have he := h.positive
  have hx := mul_le_mul_of_nonneg_left (show 3*ε^50/4 ≤ τ i-s from by
    linarith only [hs.2]) he.le
  have ha : (b-l)^2 ≤ (ε^26/2)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hg := pow_le_pow_of_le_one he.le h.small (by decide : 51 ≤ 52)
  have hd : (b-l)^2 ≤ ε*(τ i-s) := by linarith only [ha,hg,hx,sq_nonneg (ε^26)]
  constructor
  · linarith only [hd,sq_nonneg (2*b-l),sq_nonneg b,sq_nonneg (b-l)]
  · linarith only [hd,sq_nonneg (2*l-b),sq_nonneg l,sq_nonneg (b-l)]

theorem PlaneGap.compare (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hs : s ∈ Ioo ((timingData i).time ε-1) (τ i)) (hb : |b| ≤ ρ) :
    lo i * (ε*(τ i-s)+b^2) ≤ w.J (s,b) ∧ w.J (s,b) ≤ hi i * (ε*(τ i-s)+b^2) := by
  obtain ⟨h₁,h₂⟩ := hg.shape s (Ioo_subset_Ioc_self hs) b hb
  have hn := mul_nonneg hg.pos.le (sub_nonneg.mpr hs.2.le)
  have hk : (timingData i).k = i.k := by
    rw [Localization.Profile.k,timingData_P]
    exact neg_eq_iff_eq_neg.mpr (Pressure.slope_compression i)
  unfold lo hi
  rw [hk,mul_add,mul_add (max _ _)]
  constructor
  · refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hn)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg b))) ?_
    linarith only [h₁]
  · refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg b)))
    linarith only [h₂]

theorem EntranceStrip.shape (g : EntranceStrip N q ρ u d w t)
    (hg : PlaneGap ε 1 R ρ L U τ a x i w) (h : Threshold ε ρ ζ) (hq : 28 ≤ q)
    (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    lower i * (ε*(τ i-s)+l^2) ≤ (actualChart u w ρ t).J (event s l y) ∧
    (actualChart u w ρ t).J (event s l y) ≤ upper i * (ε*(τ i-s)+l^2) := by
  have ht : s ∈ Times ε τ i := interior_subset hs
  have ho := g.old ht hl.le y
  have hc := label_compare h ht (ho.2.2.trans (h.error hq i))
  have hb := hg.compare (g.incoming _ ht) ho.1.le
  have ha := (g.at_level hs hl y).2.2.2
  have hn : 0 ≤ ε*(τ i-s)+l^2 :=
    add_nonneg (mul_nonneg h.positive.le (sub_nonneg.mpr (g.incoming _ ht).2.le)) (sq_nonneg l)
  constructor
  · unfold lower
    linarith only [mul_le_mul_of_nonneg_left hc.1 (lo_pos i).le,hb.1,ha.1,
      mul_nonneg (lo_pos i).le hn]
  · unfold upper
    linarith only [mul_le_mul_of_nonneg_left hc.2 (hi_pos i).le,hb.2,ha.2,
      mul_nonneg (hi_pos i).le hn]

end MHDFourCusp.Terminal
end
