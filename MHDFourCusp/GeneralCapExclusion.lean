import MHDFourCusp.GeneralRoofProjection
import MHDFourCusp.GeneralCapPole

/-!
# Exclusion and blowup for the limiting physical solution
-/
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
open CartesianEnergy.FiniteLimit (lowerDomain trace_box future along value words_regular finite_sub)
open PressureWord (step)
open PressureWord.Ordinary (all uniform_words)
variable {η : ℕ → Space → State} {S : Set State}
  {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}
open CartesianEnergy.FiniteLimit (finer)
open CartesianEnergy.Sobolev (H words embed representative regularize regular_smooth
  regular_periods ball_data open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ}

open FullBoundary (Problem Development Greatest)
open CartesianEnergy.FiniteLimit (along value lowerDomain)
variable {ρ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
    {u : ∀ i, Development (Cauchy.problem S (g₁ i))}
    {v : Development (Cauchy.problem S g₀)} {W₀ : Cauchy.Height}
open FullAtlas (event)
open FullCover (Angles)
open PressureRows (Chart label)
open PressureWord.Top.Joint.Fiber (Budget ContactGraph impact_at_angle)
open CartesianEnergy.FiniteLimit (cap_small cap_admissible cap_room cap_center cap clock_limit chosen)
variable {t₀ X w κ a₀ b₀ W₁ : ℝ} {q₀ : Chart} {S₀ : Angles → ℝ} {Y₀ : Angles → Point}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point}
variable {A₁ X₁ : ℕ → Angles → ℝ} {T₁ Z₁ : Angles → ℝ}
open PressureRows (Eigen)
open PressureWord.Top.Joint.Fiber (PencilBounds MeasuredPencil coreWidth coreWidth_pos)
variable {a₀' : PencilBounds} {i : Family} {e : Eigen} {D₀ τ₀ : ℝ} {m₀ : ℕ}

open PressureRows (D db)
open CartesianEnergy.FiniteLimit (pole_of_prices exclusion_of_pole)
open PressureWord.Top.Joint.Fiber (ambient poleCost tubeLow tubeLow_pos tubeHigh tubeHigh_pos)


/-- The pole is measured at the fixed limiting longitude, with a
single pressure row for the entire sequence. -/
def Vertical (v : Development (Cauchy.problem S g₀)) (e : Eigen) (ε : ℝ)
    (T Z : Angles → ℝ) : Prop :=
  ∀ z, event (T z) (Z z) z ∈ frontier v.dom ∧ event (T z) (Z z) z ∉ v.dom ∧
    Tendsto (fun t => (e.scaled ε).ℓ (PressureRows.D db v.sol (event t (Z z) z)))
      (𝓝[<] (T z)) atTop ∧
    Tendsto (fun t => ‖PressureRows.D db v.sol (event t (Z z) z)‖) (𝓝[<] (T z)) atTop

theorem Columns.center (h : Columns u β ρ v t₀ ε X w A₁ X₁ T₁ Z₁)
    (z : Angles) (t : ℝ) (ht : t ∈ Ico 0 (T₁ z)) : Reached u β ρ v (event t (Z₁ z) z) :=
  (h.cover z (Z₁ z) (by rw [sub_self,abs_zero]; exact (half_pos h.width).le) t ht).reached

theorem Columns.exclusion (h : Columns u β ρ v t₀ ε X w A₁ X₁ T₁ Z₁)
    (pos : 0 < t₀) (hp : 0 < ε)
    {c C L : ℝ} (hc : 0 < c) (hC : 0 < C) (hL : 0 < L)
    (prices : ∀ z, ∀ t ∈ Ioo t₀ (T₁ z), ∀ᶠ j in along,
        1 ≤ poleCost c C L ε (A₁ j z-t) (Z₁ z-X₁ j z) *
          (e.scaled ε).ℓ (PressureRows.D db (u j).sol (event t (Z₁ z) z))) :
    Vertical v e ε T₁ Z₁ := by
  intro z
  have start : t₀ < T₁ z := (lt_add_of_pos_right _ (half_pos (pow_pos hp 50))).trans_le
    (h.time z).1
  have der (t) (ht : t ∈ Ioo t₀ (T₁ z)) :
      Tendsto (fun j => fderiv ℝ (u j).sol (event t (Z₁ z) z)) along
        (𝓝 (fderiv ℝ v.sol (event t (Z₁ z) z))) := by
    have ht' := pos.trans ht.1
    have stamp : 0 < clock (event t (Z₁ z) z) := ht'.trans_eq (FullAtlas.time_event _ _ _).symm
    exact ((h.center z t ⟨ht'.le,ht.2⟩).2.2.2 stamp).2.2.2.2.1
  have blow := (pole_of_prices (P := Cauchy.problem S g₀) (P₀ := fun j => Cauchy.problem S (g₁ j))
    (v := v) (d := u) (y := z) (ℓ := (e.scaled ε).ℓ)
    (T := fun j => A₁ j z) (Y := fun j => X₁ j z) (X := Z₁ z)
    hc hC hL hp start (h.clocks z) (h.places z) der (prices z)).2
  obtain ⟨boundary,no,norm⟩ := exclusion_of_pole (v := v)
    (ℓ := (e.scaled ε).ℓ) (X := Z₁ z) (y := z) (pos.trans start)
    (fun t ht => (h.center z t ht).1) blow
  exact ⟨boundary,no,blow,norm⟩

theorem Columns.vertical (h : Columns u β ρ v (τ₀-ε^50) ε X w (readings τ₀ ε S₁)
    (longitudes Y₁) T₁ Z₁) (press : S ⊆ Ω) (hp : 0 < ε) (pole : PoleReady i a₀' ε)
    (p : ∀ j, MeasuredPencil (u j) i a₀' e β ε τ₀ X m₀ D₀ (S₁ j) (Y₁ j)) :
    Vertical v e ε T₁ Z₁ := by
  obtain ⟨L,hL,fee⟩ := pole
  refine h.exclusion (p 0).positive hp (tubeLow_pos i a₀'.curve) (tubeHigh_pos i a₀'.w) hL ?_
  intro z t ht
  have radius := mul_pos (coreWidth_pos i a₀'.curve a₀'.w.hΔ) (pow_pos hp 6)
  have near := (h.places z).eventually (Metric.ball_mem_nhds _ radius)
  filter_upwards [near,(h.clocks z).eventually (lt_mem_nhds ht.2)] with j live late
  refine fee (p j) press z t ⟨ht.1.le,late⟩ (Z₁ z) ?_
  rw [← Real.dist_eq,dist_comm]
  exact live

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Columns.vertical
#print axioms MHDFourCusp.MHD.General.Comparison.Columns.exclusion
#print axioms MHDFourCusp.MHD.General.Comparison.Columns.center
