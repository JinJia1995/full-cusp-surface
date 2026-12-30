import MHDFourCusp.GeneralEntranceBend
import MHDFourCusp.GeneralEntranceCentral
import MHDFourCusp.PressureLabelSlope

/-!
# Curvature of the actual physical spacing on a parent cell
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
local notation (name := entryCurve) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen)
open PressureWord (step_smooth)
open MHDFourCusp.Terminal (event_label)

def move (s : Σ₁) (l : ℝ) (hl : |l| < s.ρ/2) : Σ₁ := {s with l := l, label := hl}

def along (s : Σ₁) (f : Point → ℝ) (l : ℝ) := f (event s.u l s.θ)

theorem along_diff (s : Σ₁) {l : ℝ} {f : Point → ℝ}
    (hf : ContDiffAt ℝ ∞ f (event s.u l s.θ)) :
    HasDerivAt (s.along f) (s.along (step normalIndex f) l) l :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt l (event_label s.u l s.θ)

theorem third_price (c : PlaneBounds) (i : Family) (B : ℝ) (hJ : 1 < J)
    (hk : 4 ≤ k) (hN : 3 ≤ N) (hn : 1 ≤ n) :
    ∃ L ≥ (0:ℝ), ∀ s : Sample c i B J N k n,
      |step normalIndex (step normalIndex (step normalIndex s.thickness)) s.target| ≤ L := by
  have h := thickness_words (c := c) (i := i) (B := B) (j := 3) hk hN hn hJ (by omega)
  obtain ⟨L,hL,price⟩ := h.2 [normalIndex,normalIndex,normalIndex] le_rfl
  exact ⟨L,hL,fun s => by rw [← Real.norm_eq_abs]; exact price s⟩

theorem true_positive (hJ : 1 < J) (B : ℝ) : 0 < trueCost B J := by
  have h := zero_lt_one.trans hJ
  unfold trueCost quadraticCost
  positivity

theorem curve (s : Σ₁) (hk : 2 ≤ k) {δ L : ℝ} (hL : 0 ≤ L)
    (third : ∀ v : Σ₁,
      |step normalIndex (step normalIndex (step normalIndex v.thickness)) v.target| ≤ L)
    (hδ : 0 < δ) (hr : δ < s.ρ/2) (hl : |s.l| ≤ δ)
    (small : L*(2*δ) ≤ (trueCost B J)⁻¹/4)
    (center : trueCost B J*(s.ε*(s.t-s.u)) ≤ (trueCost B J)⁻¹*δ^2/2) :
    (trueCost B J)⁻¹/4 ≤ step normalIndex (step normalIndex s.thickness) s.target := by
  have hc := true_positive s.ready.inlet.cost.one B
  have flank (l : ℝ) (eq : |l| = δ) : (trueCost B J)⁻¹*δ^2 ≤ s.along s.thickness l := by
    have h := ((s.move l (eq.trans_lt hr)).actual_gap hk).1
    rw [← eq,sq_abs,← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (mul_pos s.pos s.remaining).le) hc.le).trans h
  have mid : s.along s.thickness 0 ≤ (trueCost B J)⁻¹*δ^2/2 := by
    have h := ((s.move 0 (by simpa using hδ.trans hr)).actual_gap hk).2
    refine h.trans ?_
    change trueCost B J * (s.ε*(s.t-s.u) + (0:ℝ)^2) ≤ _
    simpa using center
  refine bend_of_values (f := s.along s.thickness)
    (g := s.along (step normalIndex s.thickness))
    (h := s.along (step normalIndex (step normalIndex s.thickness)))
    (k := s.along (step normalIndex (step normalIndex (step normalIndex s.thickness))))
    hδ (inv_pos.mpr hc) hL small ?_ (flank _ (abs_neg δ |>.trans (abs_of_pos hδ)))
    (flank _ (abs_of_pos hδ)) mid _ (abs_le.mp hl)
  intro l h
  let a := s.move l ((abs_le.mpr h).trans_lt hr)
  have hj : ContDiffAt ℝ ∞ s.thickness (event s.u l s.θ) :=
    step_smooth (a.atlas_smooth hk) normalIndex
  have h₁ := step_smooth hj normalIndex
  exact ⟨s.along_diff hj,s.along_diff h₁,s.along_diff (step_smooth h₁ normalIndex),third a⟩

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.along_diff
#print axioms MHDFourCusp.MHD.General.Entry.Sample.third_price
#print axioms MHDFourCusp.MHD.General.Entry.Sample.true_positive
#print axioms MHDFourCusp.MHD.General.Entry.Sample.curve
