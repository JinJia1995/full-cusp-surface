import MHDFourCusp.GeneralEntranceDivisor
import MHDFourCusp.GeneralEntranceInvert

/-!
# Return from actual pressure to the original material label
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
local notation (name := entryReturn) "Σ₁" => Sample c i B J N k n

open PressureRows (forward jetAt pressureX)

theorem forward_raw (s : Σ₁) :
    forward s.observed s.read (s.read s.z) s.raw = s.target := by
  have eq : forward s.observed s.read (s.read s.z) = changeAxis s.signal := by
    funext y
    simp only [forward,changeAxis,signal,map_sub]
  rw [eq,raw,change_event,← raw,s.signal_eq]
  rfl

theorem raw_inverse (s : Σ₁) :
    ∃ φ : Point → ℝ, ContDiffAt ℝ ∞ φ s.target ∧ changeAxis φ s.target = s.raw ∧
      s.signal ∘ changeAxis φ =ᶠ[𝓝 s.target] PressureRows.label := by
  obtain ⟨e,he⟩ := has_row i s.ready.inlet.hb s.pos
  have eq : e.ℓ = s.read := he.signed
  have hc : ContDiffAt ℝ ∞ s.observed s.raw :=
    s.field_regular.comp s.raw s.travel_regular
  have hd : pressureX e.ℓ (jetAt s.observed s.raw) = s.divisor s.raw := by
    rw [eq]
    change s.read (fderiv ℝ s.observed s.raw db) = fderiv ℝ s.signal s.raw db
    change _ = fderiv ℝ (s.read ∘ fun y => s.observed y - s.z) s.raw db
    rw [(s.read.hasFDerivAt.comp s.raw
      ((hc.differentiableAt (by simp)).hasFDerivAt.sub_const s.z)).fderiv]
    rfl
  obtain ⟨φ,H,hφ⟩ := PressureRows.Chart.inverse_of_smooth (n := ∞) e (s.read s.z) (by decide)
    hc (by rw [hd]; exact s.divisor_pos.ne')
  have right : forward s.observed e.ℓ (s.read s.z) s.raw = s.target := by
    rw [eq,s.forward_raw]
  refine ⟨φ, right ▸ hφ,?_,?_⟩
  · rw [← right]
    exact H.center
  · have hr : ∀ᶠ y in 𝓝 s.target,
        forward s.observed e.ℓ (s.read s.z) (changeAxis φ y) = y := by
      rw [← right]
      exact H.right
    filter_upwards [hr] with y hy
    have hl := congrArg PressureRows.label hy
    rw [PressureRows.forward_label,eq] at hl
    simpa only [Function.comp_apply,signal,map_sub] using hl

def returnMap (s : Σ₁) := changeAxis (s.raw_inverse.choose)

theorem return_smooth (s : Σ₁) : ContDiffAt ℝ ∞ s.returnMap s.target :=
  change_smooth s.raw_inverse.choose_spec.1

@[simp]
theorem return_at (s : Σ₁) : s.returnMap s.target = s.raw :=
  s.raw_inverse.choose_spec.2.1

theorem return_level (s : Σ₁) :
    s.signal ∘ s.returnMap =ᶠ[𝓝 s.target] PressureRows.label :=
  s.raw_inverse.choose_spec.2.2

theorem return_words {j : ℕ} (h : 1 ≤ j) (hk : j ≤ k) (hN : j ≤ N+1) (hn : 1 ≤ n)
    (hJ : 1 < J) : PositiveJetBound target j (returnMap : Σ₁ → Point → Point) := by
  refine inverse_positive (f := signal) h (D := 4*J) (by linarith)
    ?_ return_smooth (fun s => ?_) return_level (fun s => ?_)
  · simp only [return_at]
    exact signal_words (c := c) (i := i) (B := B) (J := J) hk hN hn
  · filter_upwards with y
    exact ⟨s.raw_inverse.choose y - PressureRows.label y,rfl⟩
  · rw [return_at]
    exact s.divisor_range.1

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.forward_raw
#print axioms MHDFourCusp.MHD.General.Entry.Sample.raw_inverse
#print axioms MHDFourCusp.MHD.General.Entry.Sample.return_smooth
#print axioms MHDFourCusp.MHD.General.Entry.Sample.return_at
#print axioms MHDFourCusp.MHD.General.Entry.Sample.return_level
#print axioms MHDFourCusp.MHD.General.Entry.Sample.return_words
