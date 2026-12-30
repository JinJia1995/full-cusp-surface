import MHDFourCusp.OrderLocation

/-!
# Uniform time ordering, attained extrema and longitudinal separation
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Cusp.FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData)
open Comparison (Expansion)
variable {I : Family → Set ℝ} {a α σ : Family → ℝ} {l : Layout I a}
    {s : Schedule} {ε δ C : ℝ} {T X : SurfaceData} {i j : Family}

/-- With a time margin δ, compare different angles and also the actual
extreme values, with the full correction σ. The spatial order is fixed. -/
structure SurfaceOrder (C ε δ : ℝ) (a α σ : Family → ℝ) (T X : SurfaceData)
    (t : ℝ) : Prop where
  location : Location C ε a α σ T X
  space : ∀ i j, i.index < j.index → ∀ y z, 4/(5*ε) < X j z - X i y
  times : ∀ i j, δ ≤ α j-α i → ∀ y z,
    (α j-α i)/(2*ε) < T j z - T i y
  extrema : ∀ i j, δ ≤ α j-α i → ∃ y z, (∀ w, T i w ≤ T i y) ∧
    (∀ w, T j z ≤ T j w) ∧ δ/(2*ε) ≤ T j z - T i y ∧
      |(T j z-T i y) - ((α j-α i)/ε+σ j-σ i)| ≤ 2*C*ε
  first : ∀ i y, t = T i y → ∀ j, α i-α j < δ

theorem Layout.prior (hd : 0 < δ) (h : δ ≤ targets s j-targets s i) :
    EarlierBy (l.predict s i) (l.predict s j) (δ/2) := by
  left
  rw [(l.leading s i).1,(l.leading s j).1]
  exact earlier_by (targets_band s i) (targets_band s j) hd h

theorem Layout.Resolved.surfaces {t : ℝ} (hr : l.Resolved s C δ ε) (hd : 0 < δ)
    (h : Location C ε a (targets s) (l.shift s) T X)
    (before : ∀ i j, EarlierBy (l.predict s i) (l.predict s j) (δ/2) →
      ∃ y z, (∀ w, T i w ≤ T i y) ∧ T i y < T j z ∧ (∀ w, T j z ≤ T j w))
    (first : ∀ i y, t = T i y → ∀ j, ¬EarlierBy (l.predict s j) (l.predict s i) (δ/2)) :
    SurfaceOrder C ε δ a (targets s) (l.shift s) T X t := by
  refine ⟨h,fun _ _ => hr.space_gap h,fun _ _ => hr.time_gap h,?_,?_⟩
  · intro i j hij
    obtain ⟨y,z,hi,_,hj⟩ := before i j (l.prior hd hij)
    have he := hr.small.1
    exact ⟨y,z,hi,hj,(div_le_div_of_nonneg_right hij (by positivity : 0 ≤ 2*ε)).trans
      (hr.time_gap h hij y z).le,h.gap i j y z⟩
  · intro i y eq j
    exact lt_of_not_ge fun e => first i y eq j (l.prior hd e)

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.prior
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.Resolved.surfaces
