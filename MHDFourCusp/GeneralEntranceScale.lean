import MHDFourCusp.GeneralEntranceShift
import MHDFourCusp.GeneralEntranceAccuracy

/-!
# A uniform change of amplitude retaining the rate margin
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryScale) "Σ₁" => Sample c i B J N k n

open PressureWord.Top.Joint.Cut (RateMargin rate_room)
open PressureWord.Top.Joint.EntryEnergy (rateCost)
variable {τ ε η : ℝ}

theorem across_units {P : ℝ → Prop} (h : ∀ᶠ η in 𝓝[>] (0:ℝ), P η) (τ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η, 0 < η → η ≤ τ*ε → P η := by
  obtain ⟨a,ha,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [eventually_small τ (half_pos ha)] with ε tiny η pos cap
  exact sub ⟨pos,cap.trans_lt (tiny.trans_lt (half_lt_self ha))⟩

structure ScaleRoom (i : Family) (G τ : ℝ) : Prop where
  above : 1 < τ
  bound : τ ≤ 2
  power : τ^51 ≤ 101/100
  rate : ∀ C : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η ∈ Icc ε (τ*ε),
    RateMargin i η (rateCost i C ε η) G

theorem scale_room (i : Family) {G : ℝ} (hG : 0 ≤ G) :
    ∃ τ : ℝ, ScaleRoom i G τ := by
  obtain ⟨a,ha,h⟩ := rate_room i G hG
  have power : ∀ᶠ τ : ℝ in 𝓝 1, τ^51 < 101/100 :=
    (show ContinuousAt (fun t : ℝ => t^51) 1 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have price : ∀ᶠ τ : ℝ in 𝓝 1, (τ-1)*i.k < a/2 :=
    (show ContinuousAt (fun t : ℝ => (t-1)*i.k) 1 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos ha)
  obtain ⟨τ,ht,hw,hs⟩ := ((show ∀ᶠ t in 𝓝[>] (1:ℝ), t ∈ Ioo 1 2 from
    Ioo_mem_nhdsGT (by norm_num)).and ((power.and price).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨τ,ht.1,ht.2.le,hw.le,?_⟩
  intro C
  filter_upwards [across_units (h.and (eventually_small C (half_pos ha))) τ,
    self_mem_nhdsWithin] with ε ok he η hη
  change 0 < ε at he
  have pos := he.trans_le hη.1
  obtain ⟨applyRate,small⟩ := ok η pos hη.2
  apply applyRate
  have err : (η-ε)*i.k / η ≤ a/2 := by
    rw [div_le_iff₀ pos]
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_right hη.2 ε) i.k_pos.le).trans ?_
    rw [show (τ*ε-ε)*i.k = ((τ-1)*i.k)*ε by ring]
    exact mul_le_mul hs.le hη.1 he.le (half_pos ha).le
  rw [rateCost,add_mul,show (η-ε)*i.k/η^2*η = (η-ε)*i.k/η by field_simp; ring]
  exact (add_le_add small err).trans_eq (add_halves _)

theorem ScaleRoom.power_le {G : ℝ} (h : ScaleRoom i G τ) (he : 0 < ε)
    (hη : η ∈ Icc ε (τ*ε)) {m : ℕ} (hm : m ≤ 51) :
    η^m ≤ 101/100*ε^m := by
  refine (pow_le_pow_left₀ (he.trans_le hη.1).le hη.2 m).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ h.above.le hm).trans h.power)
    (pow_pos he _).le

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.across_units
#print axioms MHDFourCusp.MHD.General.Entry.Sample.scale_room
#print axioms MHDFourCusp.MHD.General.Entry.Sample.ScaleRoom.power_le
