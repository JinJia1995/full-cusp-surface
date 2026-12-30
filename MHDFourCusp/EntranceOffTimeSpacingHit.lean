import MHDFourCusp.EntranceTimeFineRemainder
import MHDFourCusp.TiltedInteriorStateTame
import MHDFourCusp.EntranceInteriorRoughGeometry

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- In a spatial coefficient singleton acting on the time input,
differentiating the explicit spacing costs only the square root of
spacing. Restoring a time letter in place of a spatial one costs
three tenths; these costs combine on the actual entrance word. -/
theorem entrance_offtime_spacing_hit
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (i : Index) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L K₁ H₁ G A₁ : ℝ} {K : Set Q}
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hiα : i ∈ α) (hN : α.length = N) (ht : t dt = 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hr : (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g x))))
    (hG : |g x| ≤ G) (hH₁ : 0 ≤ H₁) (hA₁ : 0 ≤ A₁)
    (hform : ∀ y z, |A q (affineClock t d₀ g x) y z| ≤ A₁ * (‖y‖ * ‖z‖)) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let a := fun j : Axis => t x * D (dy j) g x
    let θ : InterceptParam := (LowerMatrix.normalized ε (z x),g x,a)
    ‖slopeOp e θ‖ ≤ K₁ →
    |step i (q.J ∘ F) x| ≤ H₁ * Real.sqrt (q.J p) →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let w := pulledStateJet q F (none :: α.erase i) x
    let E := g x • (-(α.count i : ℝ) • (step i (q.J ∘ F) x •
      frozenFineCLM (c q p) (actualTimeSlope q.e (z x) (g x) a w)))
    let c₁ := (symbols e).coeff θ.1
    let C := G * (α.count i : ℝ) * H₁ * ‖frozenFineCLM c₁‖ * K₁
    let S := pulledScaledSize q F ε N m x
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ j, 2*A q p (V.2 j) (E.2 j)| ≤
      m ^ (-(4/5 : ℝ)) * (6*A₁*(Real.sqrt (L*StripNorm.testedCost M L)*S*(C*S))) := by
  intro F p z a θ hK₁ hD H V w E c₁ C S
  let J := q.J p
  let U := Real.sqrt (L*StripNorm.testedCost M L)*S
  let β := none :: α.erase i
  have hα : 0 < α.length := by
    have hn : α ≠ [] := by intro hn; simp [hn] at hiα
    exact List.length_pos_iff_ne_nil.mpr hn
  have hβ : 0 < β.length := by simp [β]
  have hβN : β.length ≤ N := by
    simpa only [β,List.length_cons,(Recovery.removed hiα hN).1] using (le_rfl : N ≤ N)
  have hJ₀ : 0 ≤ J := hm.le.trans hmin
  have hU : 0 ≤ U := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hG₀ := (abs_nonneg _).trans hG
  have hK₀ := (norm_nonneg (slopeOp e θ)).trans hK₁
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hεz : SmallFrozen.scaleQ ε θ.1 = z x := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x
    rcases z x with ⟨v,k,b⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c q p = SmallFrozen.scaleCoeff ε c₁ := by
    have hh := SmallFrozen.coeff_scale he.ne' hr
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε θ.1) = _ at hh
    rw [hεz,← heq] at hh
    exact hh
  have hh := slope_test_covariance e c₁ θ ε he.ne' hr w
  rw [← hc,slopeOp_value] at hh
  have hh' : frozenFineCLM (c q p) (actualTimeSlope q.e (z x) (g x) a w) =
      frozenFineCLM c₁ (slopeOp e θ (inputUnits ε w)) := by
    change frozenFineCLM (c q p) (actualTimeSlope (e.scaled ε)
      (SmallFrozen.scaleQ ε θ.1) θ.2.1 θ.2.2 w) = _ at hh
    rw [hεz,← heq] at hh
    exact hh
  have heq' : E = g x • (-(α.count i : ℝ) • (step i (q.J ∘ F) x •
      frozenFineCLM c₁ (slopeOp e θ (inputUnits ε w)))) := by
    dsimp only [E]
    rw [hh']
  have hnorm : ‖E‖ ≤ C * (Real.sqrt J * ‖inputUnits ε w‖) := by
    rw [heq']
    simp only [norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (show 0 ≤ (α.count i : ℝ) from Nat.cast_nonneg _)]
    have hf := ((frozenFineCLM c₁).le_opNorm (slopeOp e θ (inputUnits ε w))).trans
      (mul_le_mul_of_nonneg_left ((slopeOp e θ).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _))) (norm_nonneg _))
    calc
      _ ≤ G * ((α.count i : ℝ) * ((H₁ * Real.sqrt J) *
          (‖frozenFineCLM c₁‖ * (K₁ * ‖inputUnits ε w‖)))) :=
        mul_le_mul hG (mul_le_mul_of_nonneg_left
          (mul_le_mul hD hf (norm_nonneg _) (mul_nonneg hH₁ (Real.sqrt_nonneg _)))
          (Nat.cast_nonneg _)) (by positivity) hG₀
      _ = _ := by dsimp [C]; ring
  have hw := (pulled_scaled_geometry_and_state q F ε x hm hJ₀ hJ hβ hβN).2
  have hInput : m ^ (power α + 3/10) * (Real.sqrt J * ‖inputUnits ε w‖) ≤ S :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inputUnits_norm ε he.le he₁ w) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hm.le _)).trans
      (weaken hm (hmin.trans hJ) (shift_le hiα none)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hw)
  have hpay : m ^ (power α + 3/10) * ‖E‖ ≤ C*S := calc
    _ ≤ m ^ (power α + 3/10) * (C * (Real.sqrt J * ‖inputUnits ε w‖)) :=
      mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hm.le _)
    _ = C * (m ^ (power α + 3/10) * (Real.sqrt J * ‖inputUnits ε w‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hInput hC
  let X := ‖V‖
  let Y := ‖E‖
  have hW := entrance_fine_test_norm q t d₀ g x α N m hm he heq hTest hK hα hN ht hJ hv hi hq
  have hpay' : m ^ (power α - (-(3/10 : ℝ))) * Y ≤ C*S := by simpa only [sub_neg_eq_add] using hpay
  have hpair : m^(2*power α) * (X*Y) ≤ m ^ (-(4/5 : ℝ)) * (U*(C*S)) := by
    simpa only [show -(3/10 : ℝ)-1/2 = -(4/5 : ℝ) by norm_num] using
      weak_strong_pair_shift hm hmin (norm_nonneg V) (norm_nonneg E) hU hW hpay'
  calc
    _ ≤ m^(2*power α) * (6*A₁*(X*Y)) :=
      mul_le_mul_of_nonneg_left (fine_pair_abs_le (A q p) V E A₁ hA₁ hform) (Real.rpow_nonneg hm.le _)
    _ = 6*A₁ * (m^(2*power α) * (X*Y)) := by ring
    _ ≤ 6*A₁ * (m ^ (-(4/5 : ℝ)) * (U*(C*S))) :=
      mul_le_mul_of_nonneg_left hpair (mul_nonneg (by norm_num) hA₁)
    _ = _ := by dsimp [U]; ring

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_offtime_spacing_hit
