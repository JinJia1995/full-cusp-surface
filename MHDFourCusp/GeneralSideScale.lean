import MHDFourCusp.GeneralSidePatch

/-!
# Preparing all shrinking disks from the pressure footprint
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel entranceClock torusProfile torusProfile_smooth entranceClock_smooth
  entranceClock_zero torusProfile_bound uniformClockCost)
open PressureRows (Chart Eigen Args Axis D db dy)
open PressureEnergy (Space Box event)
open FullBoundary (Problem Development Greatest)
open FullCover (Angles Slope)
open Cartesian (time spaceProj)
open scoped ContDiff
variable {q f : Chart} {e : Eigen} {U : State} {x : Point} {y : Space} {N m : ℕ}
    {K : Set Args} {A B C Y R s t₀ κ ε : ℝ}

open General (background fields)
open General.Slab (reference_offset reference_zone unit_word)
open Divergence (Field SolvesAt dt)
open Fiber.CollarInverse (FootData imagePoint footPrice normalized_footprint footprint_margin
  scaled_positive)
variable {b r ρ Δ c σ : ℝ} {L : ℕ} {g : Space → State} {z₀ : Space}

def FaceData (q : Chart) (s R c A B ε b : ℝ) (n : ℕ) :=
  FootData (q.Φ ∘ atLabel s) (q.U ∘ atLabel s) (slab q.u s) (background b) R c A B ε n

/-- The old inverse theorem uses the origin of the state estimate only
as a parameter. Switching that origin does not affect the derivative
price or the size of the image. -/
theorem FaceData.at_rest (h : FaceData q s R c A B ε b N) (he : 0 < ε) :
    DataAt q s R c A ((B*ε+‖background b-MHD.rest‖)/ε) ε N := by
  refine ⟨h.smooth,h.floor,h.position,h.regular,h.value,?_,h.physical⟩
  intro z hz
  rw [div_mul_cancel₀ _ he.ne']
  exact (norm_sub_le_norm_sub_add_norm_sub _ (background b) _).trans
    (add_le_add (h.close z hz) le_rfl)

theorem disk_slice (hΔ : 0 < Δ) (hc : 0 < c) (hA : 0 ≤ A)
    (B : ℝ) (hr : 0 < r) {a : ℝ} (hR : a < R) (m : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {b s σ : ℝ} {q : Chart} {y : Space},
      FaceData q s R c A B ε b (m+6) → 0 < σ → σ ≤ ε^8 →
      Δ*ε^2/4 ≤ |y 0| → |y 0| ≤ a →
      Slice (fun z => slab q.u s (foot q s y+σ • z)) m b r := by
  have val : ∀ᶠ ε : ℝ in 𝓝 0, B*ε < min (r/2) (1/16) :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using lt_min (half_pos hr) (show (0:ℝ) < 1/16 by norm_num))
  have deriv : ∀ᶠ ε : ℝ in 𝓝 0, footPrice A c Δ (m+6)*ε^4 < 1/8 :=
    (continuousAt_const.mul (continuousAt_id.pow 4)).eventually_lt continuousAt_const
      (by norm_num)
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num),footprint_margin hΔ hc hR A,
    val.filter_mono nhdsWithin_le_nhds,deriv.filter_mono nhdsWithin_le_nhds] with ε he fee low high
  intro b s σ q y data hs hσ away upper z hz
  have bound := FootData.sample data (show 1 ≤ m+6 by omega) hΔ hc hA he.1 he.2 hs hσ
    fee.2 away ((add_le_add upper le_rfl).trans_lt fee.1) hz
  refine ⟨bound.1.comp z (f := fun a => foot q s y+σ • a)
    (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)),?_,?_⟩
  · rw [dist_eq_norm]
    exact bound.2.1.trans_lt low
  intro n hn hm
  exact (scaled_positive he.1 hs hσ (foot q s y) z (slab q.u s) hn (bound.2.2 n hn hm)).trans high.le

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.FaceData.at_rest
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.disk_slice
