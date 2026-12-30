import MHDFourCusp.PressureDifferential
import MHDFourCusp.PhysicalTube

/-!
# Uniform control of the incoming jets used in the pressure change

Here B is the fixed constant in the mixed estimates. The constants
in this file do not depend on the reference strip, the particular
graph that produced it, or the Cauchy amplitude.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open PlaneRays (X)
open scoped ContDiff

variable {ε η D r R ρ l t b d s y x₀ B : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {q : Point} {K : Set State}

/-- Bounds on the closed chart, including its final slice. -/
theorem incoming_spacing_bounds (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i))
    (hq : q ∈ closed ((timingData i).time ε-η) (τ i) (a i))
    (k m : ℕ) (hm : k+m ≤ 6) :
    |ch.position (k+1) m q| ≤ B ∧ |ch.position (k+1) (m+1) q| ≤ B*ε := by
  have hpart (z : Point) (n : ℕ) : Mixed.part (k+1) n (X U i) z =
      Mixed.part k n (Interaction.spacing (X U i)) z := by
    rw [Mixed.part,Mixed.label_succ]
    rfl
  constructor
  · refine closed_bound (ch.trajectory.continuous (k+1) m).continuousOn ?_ hq
    intro z hz
    rw [ch.trajectory.eq (k+1) m hz,hpart]
    exact (bounds_on_past h c hz .spacing k m hm).trans (mul_one B).le
  · refine closed_bound (ch.trajectory.continuous (k+1) (m+1)).continuousOn ?_ hq
    intro z hz
    have hx : Mixed.Local (X U i) z :=
      (h.attained_in (half_sub hz)).travel.near.mono fun _ he => he.smooth
    have hj : Mixed.Local (Interaction.spacing (X U i)) z := hx.deriv (0,1)
    rw [ch.trajectory.eq (k+1) (m+1) hz,hpart,Mixed.part_succ hj]
    exact bounds_on_past h c hz .spacingTime k m hm

theorem incoming_state_bounds (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i))
    (hq : q ∈ closed ((timingData i).time ε-η) (τ i) (a i)) :
    ‖ch.state q - rest‖ ≤ B*ε ∧ ‖ch.weakWave q‖ ≤ B*ε^3 := by
  constructor
  · have e := c.estimate _ _ h.formation.regular (fun y => (h.tops.horizon_bound y).le)
    rw [← abs_of_nonneg (norm_nonneg _)]
    refine closed_bound (ch.value.smooth.continuousOn.sub continuousOn_const).norm ?_ hq
    intro z hz
    rw [abs_of_nonneg (norm_nonneg _),ch.value.eq hz]
    exact e.state _ (h.attained_in (half_sub hz)).below
  · rw [← abs_of_nonneg (norm_nonneg _)]
    refine closed_bound ch.other.smooth.continuousOn.norm ?_ hq
    intro z hz
    rw [abs_of_nonneg (norm_nonneg _),ch.other.eq hz]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg c.cost.le (pow_nonneg c.pos.le 3))).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact bounds_on_past h c hz (.weak j) 0 0 (by decide)

def μCost (B : ℝ) (i : Family) := B / |Pressure.slope i|

theorem μCost_pos (hB : 0 < B) (i : Family) : 0 < μCost B i :=
  div_pos hB (abs_pos.mpr (slope_ne i))

theorem μjet_bounds (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i)
    (hq : q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R) (k : ℕ) (hk : k < 6) :
    |w.μjet k 0 q| ≤ μCost B i ∧ |w.μjet k 1 q| ≤ μCost B i * ε^2 ∧
    |w.σ q| ≤ μCost B i * ε^2 := by
  have hs := abs_pos.mpr (slope_ne i)
  have hp := mul_pos c.pos hs
  have he : μCost B i * (ε * |Pressure.slope i|) = B*ε := by
    rw [μCost,mul_left_comm,div_mul_cancel₀ _ hs.ne',mul_comm]
  have he' : μCost B i * ε^2 * (ε * |Pressure.slope i|) = B*ε^3 := by
    rw [mul_right_comm,he]; ring
  rw [w.σ_eq hq]
  simp only [Window.μjet,denom,abs_div,abs_mul,abs_of_pos c.pos,div_le_iff₀ hp,he,he']
  exact ⟨(pressure_bounds h c w.P (w.maps hq) k 0 hk.le).1,
    (pressure_bounds h c w.P (w.maps hq) (k+1) 0 hk).2,
    (pressure_bounds h c w.P (w.maps hq) 0 0 (by decide)).2⟩

/-- Compare a point to the terminal center, moving first in label,
then in time. This retains the factor t−s even on a very short strip. -/
theorem variation {f fx ft : Scalar} {C₁ C₂ : ℝ}
    (hx : ∀ z ∈ closed l t b, HasDerivAt (fiber f z.1) (fx z) z.2 ∧ |fx z| ≤ C₁)
    (ht : ∀ z ∈ closed l t b,
      HasDerivWithinAt (fun u => f (u,z.2)) (ft z) (Ioc l t) z.1 ∧ |ft z| ≤ C₂)
    (hq : q ∈ closed l t b) :
    |f q - f (t,b)| ≤ C₁ * |q.2-b| + C₂ * (t-q.1) := by
  have hs := right_mem_Ioc.mpr (show l < t from hq.1.1.trans_le hq.1.2)
  have hv := (convex_Ioc (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => f (u,b)) (f' := fun u => ft (u,b))
    (fun u hu => (ht (u,b) ⟨hu,middle _⟩).1)
    (fun u hu => by rw [Real.norm_eq_abs]; exact (ht (u,b) ⟨hu,middle _⟩).2) hs hq.1
  simp only [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hq.1.2),neg_sub] at hv
  have hd := (convex_Ioo (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fiber f q.1) (f' := fiber fx q.1)
    (fun z hz => (hx (q.1,z) ⟨hq.1,hz⟩).1.hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact (hx (q.1,z) ⟨hq.1,hz⟩).2)
    (middle _) hq.2
  simp only [Real.norm_eq_abs,fiber,Prod.mk.eta] at hd
  exact (abs_sub_le _ (f (q.1,b)) _).trans (add_le_add hd hv)

theorem spacing_variation (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i))
    (hq : q ∈ closed ((timingData i).time ε-η) (τ i) (a i))
    (k : ℕ) (hk : k < 6) :
    |ch.position (k+1) 0 q - ch.position (k+1) 0 (τ i,a i)| ≤
      B*|q.2-a i| + B*ε*(τ i-q.1) := by
  refine variation (fx := ch.position (k+2) 0) (ft := ch.position (k+1) 1) ?_ ?_ hq
  · intro z hz
    exact ⟨ch.trajectory.label_derivative hz.1 hz.2 (k+1) 0,
      (incoming_spacing_bounds h c ch hz (k+1) 0 hk).1⟩
  · intro z hz
    exact ⟨ch.trajectory.time_derivative hz.1 hz.2 (k+1) 0,
      (incoming_spacing_bounds h c ch hz k 0 hk.le).2⟩

theorem pressure_variation (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (P : PressureJets i U ((timingData i).time ε-η) (τ i) (a i))
    (hq : q ∈ closed ((timingData i).time ε-η) (τ i) (a i))
    (k : ℕ) (hk : k ≤ 6) :
    |P.F k 0 q / denom i ε - P.F k 0 (τ i,a i) / denom i ε| ≤
      μCost B i * |q.2-a i| + μCost B i * ε^2 * (τ i-q.1) := by
  have hv : |P.F k 0 q - P.F k 0 (τ i,a i)| ≤ B*ε*|q.2-a i|+B*ε^3*(τ i-q.1) := by
    refine variation (fx := P.F (k+1) 0) (ft := P.F k 1) ?_ ?_ hq
    · intro z hz
      exact ⟨P.trace.label_derivative hz.1 hz.2 k 0,(pressure_bounds h c P hz k 0 hk).1⟩
    · intro z hz
      exact ⟨P.trace.time_derivative hz.1 hz.2 k 0,(pressure_bounds h c P hz k 0 hk).2⟩
  rw [← sub_div,abs_div,div_le_iff₀ (abs_pos.mpr (denom_ne i c.pos))]
  refine hv.trans_eq ?_
  have hn := abs_pos.mpr (slope_ne i)
  rw [μCost,denom,abs_mul,abs_of_pos c.pos]
  field_simp
  ring

theorem drift_bound (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i) (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i)) :
    |w.ray s| ≤ μCost B i * ε^2 * (τ i-s) := by
  have hv := pressure_variation h c w.P (q := (s,a i)) ⟨hs,middle _⟩ 0 (by decide)
  rw [w.P.state w.ch (show (s,a i) ∈ closed _ _ _ from ⟨hs,middle _⟩),
    w.P.state w.ch (show (τ i,a i) ∈ closed _ _ _ from
      ⟨right_mem_Ioc.mpr w.ch.start,middle _⟩),← sub_div] at hv
  simpa only [sub_self,abs_zero,mul_zero,zero_add] using hv

def μCenter (B C : ℝ) (i : Family) := (|C|+B*gamma*B)/|Pressure.slope i|

theorem μCenter_pos (hB : 0 < B) (C : ℝ) (i : Family) : 0 < μCenter B C i :=
  div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos (mul_pos hB gamma_pos) hB))
    (abs_pos.mpr (slope_ne i))

theorem center_bound (h : Ready ε η D r C T U τ a x) (c : Control ε K B)
    (w : Reference ε η R U τ a x i) :
    |w.μ (τ i,a i) - 1| ≤ μCenter B (C i) i * ε := by
  have ht : (τ i,a i) ∈ closed ((timingData i).time ε-η) (τ i) (a i) :=
    ⟨right_mem_Ioc.mpr w.ch.start,middle _⟩
  have hu := PiLp.norm_apply_le (w.ch.state (τ i,a i)-rest) p
  have hp : |w.ch.state (τ i,a i) p-rest p| ≤ B*ε :=
    (Real.norm_eq_abs _).symm.le.trans (hu.trans (pressure_close h c w.ch))
  have hv : |w.ch.main (τ i,a i)| ≤ B*ε := by
    refine closed_bound w.ch.strong.smooth.continuousOn ?_ ht
    intro z hz
    rw [w.ch.strong.eq hz]
    exact bounds_on_past h c hz .amplitude 0 0 (by decide)
  have he : w.ch.main (τ i,a i) * (gamma * w.ch.state (τ i,a i) p) - denom i ε =
      (w.ch.main (τ i,a i)-ε*Pressure.slope i) +
      w.ch.main (τ i,a i)*gamma*(w.ch.state (τ i,a i) p - rest p) := by
    simp only [rest_p,denom,gamma]
    ring
  rw [Window.μ,PressureJets.μ,w.P.value_at_contact w.ch w.domain w.hit,
    div_sub_one w.ne,abs_div,he,div_le_iff₀ (abs_pos.mpr w.ne)]
  refine le_trans (abs_add_le _ _) ?_
  have h₀ := mul_le_mul_of_nonneg_right (le_abs_self (C i)) (sq_nonneg ε)
  rw [abs_mul,abs_mul,abs_of_pos gamma_pos]
  refine (add_le_add ((main_estimate h w.ch).trans h₀) (mul_le_mul
    (mul_le_mul_of_nonneg_right hv gamma_pos.le) hp (abs_nonneg _)
      (mul_nonneg (mul_pos c.cost c.pos).le gamma_pos.le))).trans_eq ?_
  rw [μCenter,denom,abs_mul,abs_of_pos c.pos]
  have hn := abs_pos.mpr (slope_ne i)
  field_simp
  ring

end MHDFourCusp.Terminal
end
