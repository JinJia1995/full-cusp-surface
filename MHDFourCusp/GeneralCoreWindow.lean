import MHDFourCusp.GeneralCoreWidth

/-!
# Late windows at any of the four centers, allowing ties for first contact
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open FullBoundary (Problem Development Greatest)
open PressureWord.Top.Joint
open PressureWord.Top.Joint.Fiber (Budget PencilBounds MeasuredPencil coreWidth coreWidth_pos)
open CartesianEnergy.FiniteLimit (along)
open Cartesian (time spaceProj)
open FullCover (Angles)
open FullAtlas (event event_coordinates)
open PressureRows (Eigen label)
open Cauchy.FirstLimit (gap reach reach_pos ledge)
open scoped ContDiff
variable {β ε ρ X τ₀ t₀ r t W₁ D₀ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
  {u : ∀ j, Development (Cauchy.problem S (g₁ j))} {v : Development (Cauchy.problem S g₀)}
  {G : ℝ → ℝ} {i : Family} {e : Eigen} {b : PencilBounds} {m : ℕ}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {A Y : ℕ → Angles → ℝ} {T Z : Angles → ℝ}

def CoreWindow (u : ∀ j, Development (Cauchy.problem S (g₁ j))) (β ρ ε X t δ : ℝ)
    (G : ℝ → ℝ) (T Z : Angles → ℝ) : Prop :=
  ∃ h > (0:ℝ), ∀ z : Point, |axis z-X| < 2*ε^7 →
    lowered G (ε^50/2) (axis z) ≤ clock z → clock z < t+h →
    (t ≤ clock z → δ ≤ gap T Z t (axis z) (FullAtlas.transverse z)) →
    DiskPatch 5 u β (ρ/2) z

theorem NearReady.window (h : NearReady i b ρ W₁ ε) (hρ : 0 < ρ)
    (p : ∀ j, MeasuredPencil (u j) i b e β ε τ₀ X m D₀ (S₁ j) (Y₁ j))
    (press : S ⊆ Ω) (wide : Metric.ball (background β) ρ ⊆ S)
    (surf : SurfaceAt u β ε ρ W₁ v i b e τ₀ X S₁ Y₁ T Z)
    (great : ∀ j, Greatest (u j)) (good : ∀ j, Slab.Physical (u j))
    {a : ℝ} (ha : 0 < a) (restart : Restarts β (ρ/2) a)
    (plateau : ∀ y, |y-X| ≤ W₁ → G y = τ₀) (first : ∀ y, t ≤ T y)
    {δ : ℝ} (hδ : 0 < δ) :
    CoreWindow u β ρ ε X t δ G T Z := by
  let R := coreWidth i b.k b.w.Δ*ε^6
  have hR : 0 < R := mul_pos (coreWidth_pos i b.curve b.w.hΔ) (pow_pos h.small.1 6)
  have cost := pow_pos h.small.1 50
  have time (z : Point) (close : |axis z-X| < 2*ε^7)
      (late : lowered G (ε^50/2) (axis z) ≤ clock z) : τ₀-ε^50/2 ≤ clock z := by
    change G (axis z)-ε^50/2 ≤ clock z at late
    have fee : R/4 ≤ R := by linarith only [hR]
    rwa [plateau _ ((close.le.trans h.cover).trans (fee.trans h.width))] at late
  rcases le_or_gt t (τ₀-ε^50) with far|live
  · refine ⟨ε^50/2,half_pos cost,?_⟩
    intro z close late top _
    exact False.elim (by linarith only [far,time z close late,top])
  have disks := OffReady.disks h.off h.small h.tiny p press wide surf first
  obtain ⟨d,hd,later⟩ := disks.later hR surf.start live hρ press wide great good ha restart hδ
  refine ⟨d,hd,?_⟩
  intro z close late top away
  have step := close.trans_le h.cover
  rcases lt_or_ge (clock z) t with low|high
  · exact disks.earlier hR first step (by linarith only [time z close late,cost]) low
  exact later z step high (away high) top

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.NearReady.window
