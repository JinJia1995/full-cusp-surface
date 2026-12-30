import MHDFourCusp.PrefixUnitPriceBound
import MHDFourCusp.PrefixLowerAmplitudeLocal
import MHDFourCusp.PrefixLowerClock
import MHDFourCusp.PressureIncreaseFromGain

/-! Endpoint improvement of the actual regular pressure prefix, with
only the regular exterior collar contribution kept explicit. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box)
open Hierarchy (sliceSup augmented direct damping EndSigns)

variable {i : Family} {κ R D D₂ A Λ S G C J O : ℝ} {N n₀ : ℕ}
  {k : PrefixCosts i κ R D D₂ A Λ}

theorem increase_on_ready {w : UnitUpperCosts i κ R D N S G k.S}
    (mc : MassControl i κ (R+1) C) (o : FixedOrder i κ R J O n₀)
    (rows : PrefixRowCost i κ R D A)
    (p : PrefixProjectedCosts i κ R (Hierarchy.bigBound S R G k.S) N)
    {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε H₀ W V A₀ K_e C₀ G₀ : ℝ}
    (ready : k.Ready ψ b f ε (fraction i)) (he : 0 < ε) (hu : ε ≤ 1) (hD : 0 ≤ D)
    (eq : f.e = branch i ε) (hn : n₀ ≤ N)
    (unit : Recovery.UnitDensity b f w.B k.M k.H)
    (low : b.On (fun x => SmallCoefficient.Low f x ε (J+1)))
    (env : Top.Envelope f.e rest κ H₀) (hH : 0 < H₀)
    (ends : EndSigns b f G)
    (sup : ∀ t ∈ Icc b.start b.stop, sliceSup b f N S t)
    (hG : 1 ≤ G₀) (hB : C₀+3 ≤ S) (hS : 0 ≤ S)
    (hres : b.On (fun x => ∀ α : Word, α.length ≤ 13 →
      ‖(jet α (state f) x).2.2‖ ≤ (C₀+3)*ε^2))
    (hscale : ∀ t ∈ Icc b.start b.stop, Top.μ b f t ^ (1/10 : ℝ) ≤ G₀*ε)
    (threshold : LowerTest.projectedLevel N (p.cost G₀ S) rows.L₂ k.M k.H ≤ Λ)
    (scale : ShortStrip.Scale (Top.μ b f) b.start (fraction i*ε) A₀ (fraction i) ε)
    (dur : b.stop-b.start ≤ 2*ε^50)
    (smoothψ : ContDiff ℝ 1 ψ)
    (initial : augmented b f ψ (k.ν₀/ε) N b.start ≤ V)
    (he' : 0 ≤ K_e)
    (edge : ∀ t ∈ Ico b.start b.stop, Hierarchy.collars b f ψ (k.ν₀/ε) N t ≤ K_e/ε^8)
    (small :
      let K₉ := max 0 (Hierarchy.rate N (fraction i) k.S) +
        C*LowerTest.sourceFee N (Hierarchy.bigBound S R G k.S) w.T rows.L₂ (fraction i)
      let K₄ := max 0 (w.price₄ k.M k.H H₀ (fraction i) 1 C)
      let K₁ := max 0 (w.price₁ k.H 1 C) +
        C*LowerTest.slowFee N (Hierarchy.bigBound S R G k.S) w.T rows.L₂ k.η k.price
      (Real.exp (ShortStrip.threeGain A₀ (fraction i) K₉ K₄ K₁ ε)-1)*V +
        Real.exp (ShortStrip.threeGain A₀ (fraction i) K₉ K₄ K₁ ε)*(2*K_e*ε^42) ≤ W) :
    Increase b f N W := by
  let u₉ := max 0 (Hierarchy.rate N (fraction i) k.S)
  let u₄ := max 0 (w.price₄ k.M k.H H₀ (fraction i) 1 C)
  let u₁ := max 0 (w.price₁ k.H 1 C)
  let l₉ := C*LowerTest.sourceFee N (Hierarchy.bigBound S R G k.S) w.T rows.L₂ (fraction i)
  let l₁ := C*LowerTest.slowFee N (Hierarchy.bigBound S R G k.S) w.T rows.L₂ k.η k.price
  have hC := zero_le_one.trans mc.one
  have hM := k.constants.test.major
  have hm := k.constants.test.metric
  have hprice : 0 ≤ k.price := LowerMatrix.cost_nonneg hM
    k.constants.coeff.large k.positive k.constants.plan.strength.le
  have hbU : 0 ≤ Hierarchy.bigBound S R G k.S := hS.trans (le_max_left _ _)
  have hF₉ : 0 ≤ LowerTest.sourceFee N (Hierarchy.bigBound S R G k.S) w.T rows.L₂ (fraction i) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (LowerTest.regularPrice_nonneg hbU w.ht rows.large) (LowerTest.share_pos N (fraction_pos i)).le)
  have hF₁ : 0 ≤ LowerTest.slowFee N (Hierarchy.bigBound S R G k.S) w.T rows.L₂ k.η k.price :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (LowerTest.exteriorPrice_nonneg hbU w.ht rows.large k.positive) hprice)
  have hl₉ : 0 ≤ l₉ := mul_nonneg hC hF₉
  have hl₁ : 0 ≤ l₁ := mul_nonneg hC hF₁
  have h₉ : 0 ≤ u₉+l₉ := add_nonneg (le_max_left _ _) hl₉
  have h₄ : 0 ≤ u₄ := le_max_left _ _
  have h₁ : 0 ≤ u₁+l₁ := add_nonneg (le_max_left _ _) hl₁
  have hpow : ∀ n : ℕ, n ≠ 0 → ε^n ≤ 1 := fun n _ => pow_le_one₀ he.le hu
  have hr : Hierarchy.rate N (fraction i*ε) k.S ≤ u₉/ε^3 := by
    have hmul : Top.multiplier N (fraction i*ε) ≤ Top.multiplier N (fraction i) := by
      unfold Top.multiplier
      gcongr
      exact mul_le_of_le_one_right (fraction_pos i).le hu
    apply (show _ ≤ u₉ from (add_le_add_right (add_le_add_left hmul 2) _).trans (le_max_right _ _)).trans
    exact (le_div_iff₀ (pow_pos he 3)).mpr
      (mul_le_of_le_one_right (le_max_left _ _) (hpow 3 (by decide)))
  have hv₄ : w.price₄ k.M k.H H₀ (fraction i*ε) ε (C/ε^2) ≤ u₄/ε^6 := (w.price₄_bound hM hm hH.le (fraction_pos i).le he hu hC).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg he.le 6))
  have hv₁ : w.price₁ k.H ε (C/ε^2) ≤ u₁/ε^7 := (w.price₁_bound (zero_le_one.trans hm) he hu hC).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg he.le 7))
  have hkn : b.On (fun x => LowerMatrix.normalized ε (state f x) ∈ rangeSet κ (R+1)) :=
    fun t ht z hz => (ready.normalized t ht z hz).2.1
  have hU : Recovery.Product.Uniform f.e (rangeSet κ (R+1)) N
      (Hierarchy.bigBound S R G k.S) (w.T/ε) := by rw [eq]; exact w.product ε he hu
  have hupper : ∀ t ∈ Ico b.start b.stop,
    ∃ d, HasDerivWithinAt (Hierarchy.energy b f ψ (k.ν₀/ε) N) d (Ici t) t ∧
      d + damping b f ψ (k.ν₀/ε) (fraction i*ε) (fraction i*ε) N t ≤
      (u₉/ε^3) * Top.μ b f t ^ (-(9:ℝ)/10) * augmented b f ψ (k.ν₀/ε) N t +
      (u₁/ε^7) * Top.μ b f t ^ (-(1:ℝ)/2) * augmented b f ψ (k.ν₀/ε) N t +
      (u₄/ε^6) * Top.μ b f t ^ (-(4:ℝ)/5) * augmented b f ψ (k.ν₀/ε) N t +
      Hierarchy.unpaid b f ψ (k.ν₀/ε) N t := by
    intro t ht
    obtain ⟨d,hd,hv⟩ := unit_upper_ready_fixed w mc o ready he hu hD eq hn unit low env hH ends sup ht
    refine ⟨d,hd,hv.trans ?_⟩
    have hi := Ico_subset_Icc_self ht
    have hμ := ready.tube.clock.pos t hi
    have haug : 0 ≤ augmented b f ψ (k.ν₀/ε) N t :=
      add_nonneg (Hierarchy.vol_pos b hi) (Hierarchy.nonneg ready.tube ready.bounds N hi).1
    have pay {a b p : ℝ} (h : a ≤ b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hμ p).le) haug
    linarith only [pay (p := -(9:ℝ)/10) hr,pay (p := -(4:ℝ)/5) hv₄,pay (p := -(1:ℝ)/2) hv₁]
  have hlower : ∀ t ∈ Ico b.start b.stop,
      LowerTest.volume b f ψ (k.ν₀/ε) N t ≤
        1/2 * Hierarchy.weighted b f (Hierarchy.lower N)
          (Hierarchy.waveDamping b f ψ (k.ν₀/ε) (fraction i*ε)) t +
        (l₉/ε^3) * Top.μ b f t ^ (-(9:ℝ)/10) * augmented b f ψ (k.ν₀/ε) N t +
        (l₁/ε^7) * Top.μ b f t ^ (-(1:ℝ)/2) * augmented b f ψ (k.ν₀/ε) N t := by
    intro t ht
    have hi := Ico_subset_Icc_self ht
    have hμ := ready.tube.clock.pos t hi
    have lo := (projected_lower_volume_scaled_on_ready_local rows p ready he hu eq
      hG hB hS hU ends hi hres (hscale t hi) (sup t hi) threshold).2
    have hmass := (mc.recovery he hu eq ready.tube ready.bounds hkn N hi).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Hierarchy.vol_pos b hi)) hC)
    have hv := LowerTest.lower_clock_prices he hμ hF₉ hF₁ hmass lo
    unfold l₉ l₁
    exact hv.trans_eq (by ring)
  have edgeNonneg : 0 ≤ K_e/ε^8 := div_nonneg he' (pow_nonneg he.le 8)
  have est := Closing.integrate_separated_on_prefix ready.tube ready.bounds
    (show 0 ≤ u₉/ε^3+l₉/ε^3 by rw [← add_div]; exact div_nonneg h₉ (pow_nonneg he.le 3))
    (div_nonneg h₄ (pow_nonneg he.le 6))
    (show 0 ≤ u₁/ε^7+l₁/ε^7 by rw [← add_div]; exact div_nonneg h₁ (pow_nonneg he.le 7))
    edgeNonneg hupper hlower edge (right_mem_Icc.mpr b.time)
  refine Increase.of_three_gain ready.tube ready.bounds smoothψ scale h₉ h₄ h₁ he'
    edgeNonneg (le_of_eq (add_div _ _ _).symm) le_rfl
    (le_of_eq (add_div _ _ _).symm) le_rfl dur initial small est

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.increase_on_ready
