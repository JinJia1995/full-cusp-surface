import MHDFourCusp.GeneralEntranceReturn

/-!
# Identification with the inverse on the physical strip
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
local notation (name := entryRecognize) "Σ₁" => Sample c i B J N k n

open PressureRows (forward)

def atlas (s : Σ₁) := locate i s.b s.ε s.a s.r s.ρ s.d s.U s.z s.V
def resolved (s : Σ₁) := s.V ∘ changeAxis s.atlas

theorem read_travel (s : Σ₁) (y : Point) :
    forward s.V s.read (s.read s.z) (s.travel y) = changeAxis s.signal y := by
  have eq : PressureRows.label (s.travel y) = s.position y := by
    rw [travel,changeAxis,map_add,map_smul,PressureRows.label_b,smul_eq_mul,mul_one,add_sub_cancel]
  rw [forward,eq,changeAxis,signal,map_sub,observed,Function.comp_apply]
  unfold travel changeAxis
  rw [add_assoc,← add_smul]
  congr 2
  ring

theorem recognized (s : Σ₁) (hk : 2 ≤ k) :
    changeAxis s.atlas =ᶠ[𝓝 s.target] s.travel ∘ s.returnMap := by
  obtain ⟨E,he⟩ := has_row i s.ready.inlet.hb s.pos
  have inv := s.ready.inverse hk s.time s.label s.θ E he.signed
  have loc : ∀ᶠ y in 𝓝 s.physical,
      changeAxis s.atlas (forward s.V s.read (s.read s.z) y) = y := by
    rw [show s.read = E.ℓ from he.signed.symm]
    exact inv.atPoint.left
  have cont : ContinuousAt (s.travel ∘ s.returnMap) s.target :=
    (show ContinuousAt s.travel (s.returnMap s.target) by
      rw [s.return_at]; exact s.travel_regular.continuousAt).comp s.return_smooth.continuousAt
  rw [← s.travel_map,← s.return_at] at loc
  filter_upwards [cont.eventually loc,s.return_level] with y hy h
  simp only [Function.comp_apply] at h hy ⊢
  rw [s.read_travel] at hy
  have eq : changeAxis s.signal (s.returnMap y) = y := by
    let t := s.raw_inverse.choose y - PressureRows.label y
    rw [changeAxis,h]
    change y + t • db + (PressureRows.label y - PressureRows.label (y + t • db)) • db = y
    rw [map_add,map_smul,PressureRows.label_b,smul_eq_mul,mul_one,add_assoc,← add_smul]
    simp
  rwa [eq] at hy

theorem atlas_eq (s : Σ₁) (hk : 2 ≤ k) :
    s.atlas =ᶠ[𝓝 s.target] s.position ∘ s.returnMap := by
  filter_upwards [s.recognized hk] with y hy
  have h := congrArg PressureRows.label hy
  simpa only [Function.comp_apply,travel,changeAxis,map_add,map_smul,PressureRows.label_b,
    smul_eq_mul,mul_one,add_sub_cancel] using h

theorem resolved_eq (s : Σ₁) (hk : 2 ≤ k) :
    s.resolved =ᶠ[𝓝 s.target] s.observed ∘ s.returnMap :=
  (s.recognized hk).fun_comp s.V

theorem transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Σ₁ → Point → E} {j : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) (hn : 1 ≤ n)
    (hJ : 1 < J) (h₁ : 1 ≤ k) (hf : SmoothJetBound raw j f) :
    SmoothJetBound target j (fun s => f s ∘ s.returnMap) := by
  have hb := return_words (c := c) (i := i) (B := B) (j := max j 1)
    (le_max_right _ _) (max_le hk h₁) (max_le hN (by omega)) hn hJ
  exact SmoothJetBound.pull_clock_positive (by simpa only [return_at] using hf)
    ⟨hb.1,fun a ha hp => hb.2 a ha (hp.trans (le_max_left _ _))⟩

theorem resolved_words {j : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) (hn : 1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (resolved : Σ₁ → Point → State) :=
  (transfer hk hN hn hJ (by omega) (observed_words hk hN)).germ (fun s => s.resolved_eq h₂)

theorem resolved_centered {j : ℕ} (hk : j ≤ k) (hN : j ≤ N+1) (hn : 1 ≤ n)
    (hJ : 1 < J) (h₂ : 2 ≤ k) :
    SmoothJetBound target j (fun (s : Σ₁) y => s.ε⁻¹ • (s.resolved y - background s.b)) := by
  have b : SmoothJetBound raw j (fun (s : Σ₁) y => s.ε⁻¹ • s.delta y) := by
    simpa only [pow_one] using difference (c := c) (i := i) (B := B) (J := J)
      hk hN (a := 1) hn
  apply (transfer hk hN hn hJ (by omega) (b.add (shorter center_words hN))).germ
  intro s
  filter_upwards [s.resolved_eq h₂] with y h
  simp only [h,Function.comp_apply,delta,centered,← smul_add,sub_add_sub_cancel]

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.read_travel
#print axioms MHDFourCusp.MHD.General.Entry.Sample.recognized
#print axioms MHDFourCusp.MHD.General.Entry.Sample.atlas_eq
#print axioms MHDFourCusp.MHD.General.Entry.Sample.resolved_eq
#print axioms MHDFourCusp.MHD.General.Entry.Sample.transfer
#print axioms MHDFourCusp.MHD.General.Entry.Sample.resolved_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.resolved_centered
