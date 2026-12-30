import MHDFourCusp.SmallOrderData

/-!
# Size of the integrating factors on an incoming tube

The entrance spacing is of order ε^51 and the compression rate is
of order ε. For a loss μ^(-s), the exponent of the integrating factor
is therefore of order ε^(51(1-s)-1). The lower bound concerns the
entrance value. The upper bound holds at every time, uniformly over
all cells, including their prefixes.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord
open MHD.PressureWord.Top (μ)

variable {ε R ρ L δ κ : ℝ} {q : ℕ} {τ a x : Family → ℝ}
  {U : PlaneRays.Profile} {i : Family}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {E A H M K G Y Z D₁ Λ : ℝ} {n n₀ : ℕ} {B : Box}

namespace SmallFactor

def lowerCost (i : Family) (s : ℝ) :=
  ShortStrip.price (i.k/2) (fraction i) 2 s

def upperCost (i : Family) (ρ L R s : ℝ) :=
  1 + 2 * |ShortStrip.price (cap i L ρ) (fraction i) R s|

theorem lower_pos (i : Family) {s : ℝ} (hs : s < 1) : 0 < lowerCost i s := by
  have := i.k_pos
  have := fraction_pos i
  have := sub_pos.mpr hs
  unfold lowerCost ShortStrip.price
  positivity

theorem upper_pos (i : Family) (ρ L R s : ℝ) : 0 < upperCost i ρ L R s := by
  unfold upperCost
  positivity

/-- A sharp bound at the entrance together with a uniform bound throughout. -/
structure Growth (B : Box) (f : ℝ → ℝ) (c C ε p : ℝ) : Prop where
  first : 1 + c * ε ^ p ≤ f B.start
  last : f B.start ≤ 1 + C * ε ^ p
  bounds : ∀ s ∈ Icc B.start B.stop, 1 ≤ f s ∧ f s ≤ f B.start

theorem Growth.upper {f : ℝ → ℝ} {c C p : ℝ} (h : Growth B f c C ε p)
    {s : ℝ} (hs : s ∈ Icc B.start B.stop) : f s ≤ 1 + C * ε ^ p :=
  (h.bounds s hs).2.trans h.last

def hierarchyCost (i : Family) (ρ L G : ℝ) (n : ℕ) :=
  upperCost i ρ L (Hierarchy.rate n (fraction i) G) (9/10)

def topCost (i : Family) (ρ L : ℝ) (n : ℕ) :=
  upperCost i ρ L (2 + Top.multiplier n (fraction i)) (4/5)

structure Admissible (i : Family) (ρ L G : ℝ) (n : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  error : Leading.shift i L ρ * ε ≤ i.k/2
  high : hierarchyCost i ρ L G n * ε ^ ((41:ℝ)/10) ≤ 1
  top : topCost i ρ L n * ε ^ ((46:ℝ)/5) ≤ 1

theorem admissible (i : Family) (ρ L G : ℝ) (n : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Admissible i ρ L G n ε := by
  have small (p J : ℝ) (hp : 0 < p) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), J * ε ^ p ≤ 1 := by
    have ht : Tendsto (fun ε : ℝ => J * ε ^ p) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hp.ne',mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
          ((continuous_const.mul (Real.continuous_rpow_const hp.le)).tendsto (0:ℝ))
          (f := fun ε : ℝ => J * ε ^ p))
    exact (ht.eventually_lt_const zero_lt_one).mono fun _ h => h.le
  have ht : ∀ᶠ ε in 𝓝 (0:ℝ), Leading.shift i L ρ * ε < i.k/2 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simp only [id_eq,mul_zero]; exact half_pos i.k_pos)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    ht.filter_mono nhdsWithin_le_nhds,
    small _ (hierarchyCost i ρ L G n) (by norm_num : (0:ℝ) < 41/10),
    small _ (topCost i ρ L n) (by norm_num : (0:ℝ) < 46/5)] with ε he hx h₁ h₂
  exact ⟨he.1,he.2,hx.le,h₁,h₂⟩

theorem four (ρ L : ℝ) (G : Family → ℝ) (n : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, Admissible i ρ L (G i) n ε :=
  eventually_all.mpr fun i => admissible i ρ L (G i) n

private theorem exact_power {s : ℝ} (hs : s < 1) (he : 0 < ε) :
    Time.potential s 2 (fraction i * ε) (i.k / 2 * ε^51) =
    lowerCost i s * ε ^ (51*(1-s)-1) := by
  have hk := half_pos i.k_pos
  have hf := fraction_pos i
  have h := sub_pos.mpr hs
  unfold Time.potential lowerCost ShortStrip.price
  rw [Real.mul_rpow hk.le (pow_pos he 51).le, ← Real.rpow_natCast_mul he.le,
    Real.rpow_sub he, Real.rpow_one]
  norm_num
  field_simp
  ring

variable {f : PressureRows.Chart}

theorem growth (h : TubeBounds ε ρ L K i τ B f)
    {s p J : ℝ} (hs : s < 1) (hp : 51*(1-s)-1 = p) (hJ : 2 ≤ J) (hR : J ≤ R)
    (herr : Leading.shift i L ρ * ε ≤ i.k/2)
    (ht : upperCost i ρ L R s * ε ^ p ≤ 1) :
    Growth B (fun t => Real.exp (Time.potential s J (fraction i * ε) (μ B f t)))
      (lowerCost i s) (upperCost i ρ L R s) ε p := by
  have he := h.scale.pos
  have hf := h.clock.rate
  have hj := zero_le_two.trans hJ
  have hs' := sub_pos.mpr hs
  have hm := (h.clock.pos _ (left_mem_Icc.mpr B.time)).le
  have hd := mul_pos hf hs'
  have h₀ := div_nonneg hj hd.le
  have h₃ := Real.rpow_nonneg hm (1-s)
  let P := Time.potential s J (fraction i * ε) (μ B f B.start)
  have hP : 0 ≤ P := mul_nonneg h₀ h₃
  have hle : P ≤ ShortStrip.price (cap i L ρ) (fraction i) R s * ε ^ p := by
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hR hd.le) h₃).trans ?_
    simpa only [Nat.cast_zero,sub_zero,pow_zero,div_one,hp] using
      ShortStrip.power h.scale hm (hj.trans hR) hs 0
  refine ⟨?_,?_,?_⟩
  · have hw : i.k/2 * ε^51 ≤ μ B f B.start := by
      have hbound := mul_le_mul_of_nonneg_right herr (pow_pos he 51).le
      have hdiff := (abs_le.mp h.entrance).1
      rw [show ε^52 = ε*ε^51 by ring] at hdiff
      linarith only [hbound,hdiff]
    have hu := mul_le_mul (div_le_div_of_nonneg_right hJ hd.le)
      (Real.rpow_le_rpow (mul_pos (half_pos i.k_pos) (pow_pos he 51)).le hw hs'.le)
      (Real.rpow_nonneg (mul_pos (half_pos i.k_pos) (pow_pos he 51)).le _) h₀
    rw [← hp, ← exact_power hs he, add_comm]
    exact (add_le_add_right hu 1).trans (Real.add_one_le_exp _)
  · have hu : 2 * P ≤ upperCost i ρ L R s * ε ^ p := by
      refine (mul_le_mul_of_nonneg_left hle zero_le_two).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans
          (le_add_of_nonneg_left zero_le_one)) (Real.rpow_nonneg he.le _)
    have hb : |P| ≤ 1 := by rw [abs_of_nonneg hP]; linarith only [hu,ht]
    have hv := (le_abs_self _).trans (Real.abs_exp_sub_one_le hb)
    rw [abs_of_nonneg hP] at hv
    change Real.exp P ≤ _
    linarith only [hv,hu]
  · intro t ht'
    have hm' := (h.clock.pos t ht').le
    exact ⟨Real.one_le_exp (mul_nonneg h₀ (Real.rpow_nonneg hm' _)),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hm' (Closing.fall h.clock ht') hs'.le) h₀)⟩

end SmallFactor
end MHDFourCusp.Terminal.EntranceCell
end
