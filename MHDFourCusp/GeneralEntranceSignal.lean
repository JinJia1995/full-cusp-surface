import MHDFourCusp.GeneralEntranceDifference

/-!
# All derivatives in the pressure error pay only the scale of the selected row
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
local notation (name := entrySignal) "Σ₁" => Sample c i B J N k n

def read (s : Σ₁) := Pressure.row (s.ε*gauge i s.b)
def datum (s : Σ₁) (y : Point) := s.read (s.basic y-s.z)
def signal (s : Σ₁) (y : Point) := s.read (s.observed y-s.z)

theorem read_eq (s : Σ₁) (v : State) :
    s.read v = (gauge i s.b)⁻¹ * coord p (s.ε⁻¹ • v) := by
  rw [read,Pressure.row,ContinuousLinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    mul_inv,mul_left_comm,mul_assoc,mul_comm s.ε⁻¹]

theorem tip_bound : Bound (fun s : Σ₁ => s.ε⁻¹ • (s.z-background s.b)) := by
  refine ⟨max B 0,le_max_right _ _,fun s => ?_⟩
  obtain ⟨_,_,inc,_⟩ := s.ready.inlet.tip.data
  have lim := s.ready.inlet.band.background_trace inc
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr s.pos),← div_eq_inv_mul]
  exact ((div_le_iff₀ s.pos).mpr lim).trans (le_max_left _ _)

theorem datum_words :
    SmoothJetBound raw (N+1) (datum : Σ₁ → Point → ℝ) := by
  have sub : SmoothJetBound raw (N+1) (fun (s : Σ₁) y => s.ε⁻¹ • (s.basic y-s.z)) := by
    apply (center_words.sub (SmoothJetBound.const_family tip_bound)).germ
    intro s
    filter_upwards with y
    rw [centered,← smul_sub,sub_sub_sub_cancel_right]
  apply ((gauge_words _).smul (sub.linear (coord p))).germ
  intro s
  exact Eventually.of_forall fun y => s.read_eq _

theorem signal_error {j a : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) (ha : a+1 ≤ n) :
    SmoothJetBound raw j (fun (s : Σ₁) y => (s.ε^a)⁻¹ * (s.signal y-s.datum y)) := by
  have h : SmoothJetBound raw j (fun (s : Σ₁) y =>
      (s.ε^(a+1))⁻¹ • s.delta y) := difference hk hN ha
  apply ((gauge_words _).smul (h.linear (coord p))).germ
  intro s
  filter_upwards with y
  rw [signal,datum,← map_sub,sub_sub_sub_cancel_right,s.read_eq,
    delta,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,pow_succ,mul_inv]
  ring

theorem signal_words {j : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) (hn : 1 ≤ n) :
    SmoothJetBound raw j (signal : Σ₁ → Point → ℝ) := by
  have h : SmoothJetBound raw j (fun (s : Σ₁) y => s.signal y-s.datum y) := by
    simpa only [pow_zero,inv_one,one_mul] using
      signal_error (c := c) (i := i) (B := B) (J := J) hk hN (a := 0) hn
  apply (h.add (shorter datum_words hN)).germ
  intro s
  filter_upwards with y
  rw [sub_add_cancel]

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.read_eq
#print axioms MHDFourCusp.MHD.General.Entry.Sample.tip_bound
#print axioms MHDFourCusp.MHD.General.Entry.Sample.datum_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.signal_error
#print axioms MHDFourCusp.MHD.General.Entry.Sample.signal_words
