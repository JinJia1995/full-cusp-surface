import MHDFourCusp.TiltedCollarInterior
import MHDFourCusp.TiltedCollarFootprint
import MHDFourCusp.TiltedCollarCylinder

/-!
# Full side disks on a single development, from entrance data alone

The radius ε⁸/4 pays both the ε¹⁸ pressure-root window and the wider
support of the old-cut verification. None of the hypotheses concerns
the field to the future of the entrance (except greatestness).
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8100
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp FullBoundary Set Filter Topology
open Cartesian (time spaceProj)
open Fiber (atLabel)
open Fiber.CollarInverse (FootData imagePoint footPrice normalized_footprint footprint footprint_margin)
open PressureRows (Chart db)
open scoped ContDiff
local notation "Y" => Strip.Point 2

variable {P : Problem 2 State} {u : Development P} {q : Chart}
  {ε σ s Δ c A B R b η ρ : ℝ} {m : ℕ} {y : Y}

def Incoming (q : Chart) (s R : ℝ) (O : Set Point) : Prop :=
  ∀ z : Y, |z 0| < R → let p := q.graph (atLabel s z)
    p ∈ O ∧ ContDiffAt ℝ ∞ q.u p ∧ ∀ᶠ w in 𝓝 p, Divergence.SolvesAt q.u w

def foot (q : Chart) (s : ℝ) := imagePoint (q.Φ ∘ atLabel s)

theorem foot_event (q : Chart) (s : ℝ) (z : Y) :
    atLabel s (foot q s z) = q.graph (atLabel s z) := by
  rw [Chart.graph,label_at,foot,imagePoint,atLabel,map_add,map_smul,Cartesian.spatial_single,
    ← add_assoc]
  rfl

def DataAt (q : Chart) (s R c A B ε : ℝ) (m : ℕ) :=
  FootData (q.Φ ∘ atLabel s) (q.U ∘ atLabel s) (slab q.u s) MHD.rest R c A B ε m

theorem incoming_base (hΔ : 0 < Δ) (hc : 0 < c) (hA : 0 ≤ A) (hm : 1 ≤ m)
    (he : 0 < ε) (hs : 0 < σ) (hσ : σ ≤ ε^8)
    (buffer : 2*(A+1)*ε^8 < c*(Δ*ε^2/8)^3)
    (away : Δ*ε^2/4 ≤ |y 0|) (width : |y 0|+Δ*ε^2/8 < R)
    (data : DataAt q s R c A B ε m) (old : Incoming q s R u.dom) :
    Base u q.u s σ (foot q s y) := by
  intro p ht hp
  let x := foot q s y
  let z := σ⁻¹ • (spaceProj 2 p-x)
  have hz : ‖z‖ ≤ 2 := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs]
    change ‖spaceProj 2 p-x‖ < σ/2 at hp
    linarith only [hp,hs]
  have first (w : Y) (hw : |w 0| < R) : ‖fderiv ℝ (q.Φ ∘ atLabel s) w‖ ≤ A := by
    have b := data.position w hw 1 le_rfl hm
    rwa [← norm_iteratedFDeriv_fderiv (n := 0),norm_iteratedFDeriv_zero] at b
  obtain ⟨a,hit,_,hi,_⟩ := footprint (by positivity : 0 < Δ*ε^2/8) hc hA hs
    ((mul_le_mul_of_nonneg_left hσ (by positivity)).trans_lt buffer)
    (by linarith only [away] : 2*(Δ*ε^2/8) ≤ |y 0|) width data.smooth first data.floor hz
  have eq : q.graph (atLabel s a) = p := by
    change foot q s a = x + σ • (σ⁻¹ • (spaceProj 2 p-x)) at hit
    rw [smul_inv_smul₀ hs.ne',add_sub_cancel] at hit
    rw [← foot_event,hit,← ht,reconstruct]
  have h := old a hi
  dsimp only at h
  rwa [eq] at h

/-- In the small-amplitude range the integer rounding leaves enough
of the half-ball for the restart support after past-complete gluing. -/
theorem scale_room (he : 0 < ε) (small : ε ≤ 1/3) :
    ∃ L : ℕ, 0 < (L:ℝ) ∧ 3*ε^8/4 ≤ (L:ℝ)⁻¹ ∧ (L:ℝ)⁻¹ ≤ ε^8 := by
  let L := ⌈(ε^8)⁻¹⌉₊
  have low : (ε^8)⁻¹ ≤ (L:ℝ) := Nat.le_ceil _
  have up : (L:ℝ) < (ε^8)⁻¹+1 := Nat.ceil_lt_add_one (by positivity)
  have hl : 0 < (L:ℝ) := lt_of_lt_of_le (by positivity) low
  have cheap : ε^8 ≤ 1/3 := (pow_le_of_le_one he.le (by linarith) (by decide : (8:ℕ) ≠ 0)).trans small
  refine ⟨L,hl,?_,?_⟩
  · rw [← one_div,le_div_iff₀ hl]
    have u := mul_lt_mul_of_pos_left up (show 0 < ε^8 by positivity)
    rw [mul_add,mul_inv_cancel₀ (by positivity),mul_one] at u
    linarith only [cheap,u]
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity) low

theorem short_height (hr : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ σ : ℝ, ε^8/2 ≤ σ →
      6*ε^50 < min (ρ*σ/2) (σ/16) := by
  filter_upwards [Ioo_mem_nhdsGT (show 0 < (1:ℝ)/200 by norm_num),
    Ioo_mem_nhdsGT (show 0 < ρ/200 by positivity)] with ε he hu
  intro σ hs
  have e := he.1
  have k : ε^42 ≤ ε := pow_le_of_le_one he.1.le (by linarith only [he.2]) (by decide)
  have b : ε^50 ≤ ε*ε^8 := by
    simpa only [← pow_add] using mul_le_mul_of_nonneg_right k (pow_pos e 8).le
  have a := mul_lt_mul_of_pos_right he.2 (pow_pos e 8)
  have c' := mul_lt_mul_of_pos_right hu.2 (pow_pos e 8)
  exact lt_min (by linarith only [b,c',mul_le_mul_of_nonneg_left hs hr.le,pow_pos e 50])
    (by linarith only [b,a,hs,pow_pos e 50])

theorem disk_threshold_with_range (hΔ : 0 < Δ) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hR : b < R) (hη : 0 < η) (hΩ : Metric.ball MHD.rest η ⊆ MHD.Ω) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} (u : Development P) (q : Chart) (s : ℝ) (y : Y),
      Physical u q.u η → 0 < s → DataAt q s R c A B ε (m+6) → Incoming q s R u.dom →
      Δ*ε^2/4 ≤ |y 0| → |y 0| ≤ b →
      Interior u q.u s (ε^8/4) (6*ε^50) ε C m (foot q s y) ∧
      ∀ p, s ≤ time 2 p → time 2 p - s ≤ 6*ε^50 → ‖spaceProj 2 p - foot q s y‖ ≤ ε^8/4 →
        q.u p ∈ Metric.ball MHD.rest η := by
  have level : 1 ≤ m+6 := by omega
  obtain ⟨ρ,hρ,C,hC,loc⟩ := local_patch
    (hB.trans (le_max_left B (footPrice A c Δ (m+6)))) hη hΩ m
  refine ⟨C,hC,?_⟩
  filter_upwards [normalized_footprint MHD.rest level hΔ hc hA B hR,loc,
    footprint_margin hΔ hc hR A,short_height hρ,
    Ioc_mem_nhdsGT (show (0:ℝ)<1/3 by norm_num)] with ε prep localSolve fee short he
  intro P u q s y sys hs data old away upper
  obtain ⟨L,hL,room,hσ⟩ := scale_room he.1 he.2
  have pos : 0 < (L:ℝ)⁻¹ := inv_pos.mpr hL
  have low : ε^8/2 ≤ (L:ℝ)⁻¹ := by linarith only [room,pow_pos he.1 8]
  obtain ⟨v,hv⟩ := localSolve L s _ _ hL low (prep data pos hσ away upper)
  have base := incoming_base hΔ hc hA level he.1 pos hσ fee.2 away
    ((add_le_add upper le_rfl).trans_lt fee.1) data old
  obtain ⟨inside,range⟩ := hv.attach_with_range sys hs pos (mul_pos hρ pos) base (short _ low)
  have sub : ε^8/4 ≤ 3*(L:ℝ)⁻¹/8 := by linarith only [room,pow_pos he.1 8]
  exact ⟨fun p ht hd hz => inside p ht hd (hz.trans sub),
    fun p ht hd hz => range p ht hd (hz.trans sub)⟩

theorem disk_threshold (hΔ : 0 < Δ) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hR : b < R) (hη : 0 < η) (hΩ : Metric.ball MHD.rest η ⊆ MHD.Ω) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} (u : Development P) (q : Chart) (s : ℝ) (y : Y),
      Physical u q.u η → 0 < s → DataAt q s R c A B ε (m+6) → Incoming q s R u.dom →
      Δ*ε^2/4 ≤ |y 0| → |y 0| ≤ b →
      Interior u q.u s (ε^8/4) (6*ε^50) ε C m (foot q s y) := by
  obtain ⟨C,hC,ev⟩ := disk_threshold_with_range hΔ hc hA hB hR hη hΩ m
  exact ⟨C,hC,ev.mono fun _ done _ u q s y sys hs data old away upper =>
    (done u q s y sys hs data old away upper).1⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.incoming_base
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.disk_threshold
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.disk_threshold_with_range
