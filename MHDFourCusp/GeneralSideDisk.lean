import MHDFourCusp.GeneralSideScale
import MHDFourCusp.GeneralSlab

/-!
# Physical side disks in every allowed state domain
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

theorem disks_in (hΔ : 0 < Δ) (hc : 0 < c) (hA : 0 ≤ A) (B : ℝ)
    (hr : 0 < r) (hsafe : General.Slab.Safe r) {a : ℝ} (hR : a < R) (hm : 1 ≤ m) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b ∈ fields,
      ∀ {W : Set State} {g : Cauchy.Datum} (u : Development (Cauchy.problem W g))
        (q : Chart) (s : ℝ) (y : Space),
      Greatest u → W ⊆ Ω → Metric.ball (background b) r ⊆ W →
      (∀ p ∈ u.dom, q.u p = u.sol p) → 0 < s →
      FaceData q s R c A B ε b (m+6) → Incoming q s R u.dom →
      Δ*ε^2/4 ≤ |y 0| → |y 0| ≤ a →
      Interior u q.u s (ε^8/4) (6*ε^50) ε C m (foot q s y) ∧
      ∀ p, s ≤ time 2 p → time 2 p - s ≤ 6*ε^50 → ‖spaceProj 2 p - foot q s y‖ ≤ ε^8/4 →
        q.u p ∈ Metric.ball (background b) r := by
  obtain ⟨ρ,hρ,C,hC,solve⟩ := patch_near hm hr
  refine ⟨C,hC,?_⟩
  filter_upwards [disk_slice hΔ hc hA B hr hR m,footprint_margin hΔ hc hR A,
    short_height hρ,Ioc_mem_nhdsGT (show (0:ℝ)<1/3 by norm_num)] with ε prep fee short he
  intro b hb W g u q s y greatest press sub same hs data old away upper
  obtain ⟨L,hL,room,hσ⟩ := scale_room he.1 he.2
  have pos : 0 < (L:ℝ)⁻¹ := inv_pos.mpr hL
  have low : ε^8/2 ≤ (L:ℝ)⁻¹ := by linarith only [room,pow_pos he.1 8]
  obtain ⟨v,hv,range⟩ := solve b hb L s (foot q s y) (slab q.u s) ε he.1 hL low
    (prep data pos hσ away upper)
  have base := incoming_base hΔ hc hA (show 1 ≤ m+6 by omega) he.1 pos hσ fee.2 away
    ((add_le_add upper le_rfl).trans_lt fee.1) (data.at_rest he.1) old
  obtain ⟨inside,values⟩ := hv.attach_in greatest press rfl rfl (fun _ => rfl) same
    range (fun p ht hx => sub (range p ht hx)) ((hsafe.cone hb).1.speed g)
    hs pos (mul_pos hρ pos) base (short _ low)
  have fit : ε^8/4 ≤ 3*(L:ℝ)⁻¹/8 := by linarith only [room,pow_pos he.1 8]
  exact ⟨fun p ht hd hz => inside p ht hd (hz.trans fit),
    fun p ht hd hz => values p ht hd (hz.trans fit)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.disks_in
