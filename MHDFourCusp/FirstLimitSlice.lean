import MHDFourCusp.FirstLimitCap

/-!
# The entire first horizontal section of the finite-order limit

The pointwise cap height need not be bounded below as a regular
point approaches a contact. Each admissible ledge already contains
the whole half-open slab. Every missing endpoint is accounted for
by the earliest family and belongs to the same greatest development's
frontier.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open PressureEnergy hiding event
open Cusp Set Filter Topology Regional RegularCost FullBoundary Family
open FullCover (Angles)
open FullAtlas (event)
open MHDFourCusp.Cauchy (OrderedEvents contacts SurfaceData Joined event_mem_iff)
open MHDFourCusp.Cauchy.FirstLimit (gap longer)
open PressureRows (Chart label)
open PressureWord (jet)
open PressureWord.Top.Joint.Fiber (Budget coreWidth coreWidth_pos atLabel CenteredPencil Source)
open PressureWord.Top.Joint.Collar (fixedEigen)
open MHDFourCusp.Cauchy (TorusPeriodic Admissible)
open MHDFourCusp.Cauchy.FirstLimit (ledge)
open scoped ContDiff

theorem limit_slice (w : Budget) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {N : ℕ} (hN : 21 ≤ N) {r₀ c₀ : ℝ} (hr : 0 < r₀) (ball : Ball c₀) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ {D C V U τ a x}, Ready ε 1 D r₀ C V U τ a x →
    ∀ {B m L F : ℝ} {n p q : ℕ}, ε^q/2+L*ε ≤ c₀ → 0 ≤ L →
      Reference N ε B m L n V U τ x → (∀ y, 2*ε^50 < V y) →
    ∀ {η : Space → State} {ξ : ℕ → Space → State}
      {d : ∀ j, Development (perturbedProblem ε (ξ j))}
      {v : Development (perturbedProblem ε η)},
      (∀ j, (ContDiff ℝ ∞ (ξ j) ∧ GraphStep.Periods (ξ j)) ∧ SmallData N P ε (ξ j) ∧
        (∀ z, Divergence.datumDiv (ξ j) z = 0) ∧ Arrival N q F p V U (d j)) →
      (∀ z, Divergence.datumDiv η z = 0) → Greatest v →
      (∀ z ∈ lowerDomain V ε, v.sol z ∈ Metric.closedBall rest c₀ ∧
        Tendsto (fun j => (d j).sol z) along (𝓝 (v.sol z))) →
    ∀ {times places : SurfaceData} {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point},
      let i := rightFast
      let t₀ := τ i-ε^50
      let T := times i
      let X := places i
      0 < t₀ → OrderedEvents times places → Continuous T →
      (∀ y, T y ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50)) →
      TorusPeriodic T → (∀ j y, X (Terminal.turn j y) = X y) →
      (∀ y z, T y-T z ≤ 9/16*dist y z) →
      (∀ j, ∃ (q₀ : Chart) (l b : Strip.Point 2) (r κ c A : ℝ),
        0 < r ∧ l 0 = -r ∧ b 0 = r ∧
        (∀ z : Fin 2, l z.succ = 0) ∧ (∀ z : Fin 2, b z.succ = 2*Real.pi) ∧
        Source (d j) q₀ t₀ ε c k A l b ∧ q₀.e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc l b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) ∧
        Nonempty (CenteredPencil (d j) q₀ t₀ i ε κ w l b (S j) (Y j)) ∧
        (∀ y z, |label (Y j y)-label (Y j z)| ≤ ‖y-z‖) ∧
        (∀ y z, |S j y-S j z| ≤ ‖y-z‖)) →
      (∀ y, Tendsto (fun j => t₀+S j y) along (𝓝 (T y))) →
      (∀ y, |X y-x i| ≤ ε^24) →
      (∀ y, Tendsto (fun j => label (Y j y)) along (𝓝 (X y))) →
      (∀ y, event (T y) (X y) y ∈ frontier v.dom ∧ event (T y) (X y) y ∉ v.dom) →
      ∃ t > (0:ℝ), Joined.Minimum times t ∧ (∀ i y, t = times i y → i = rightFast) ∧
        IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ p, 0 ≤ clock p → clock p < b → p ∈ v.dom} t ∧
        (∀ x y, (event t x y ∉ v.dom ↔ ∃ i, t = times i y ∧ x = places i y) ∧
          (event t x y ∉ v.dom ↔ t = times rightFast y ∧ x = places rightFast y) ∧
          (event t x y ∉ v.dom → event t x y ∈ frontier v.dom)) ∧
        ∀ z, 0 ≤ clock z → clock z ≤ t → z ∉ contacts times places →
          z ∈ v.dom ∧ MaterialPath.physicalDiv v z = 0 ∧ v.sol z ∈ Metric.closedBall rest c₀ ∧
          Tendsto (fun j => (d j).sol z) along (𝓝 (v.sol z)) ∧
          (0 < clock z → ContDiffAt ℝ 5 v.sol z ∧
            Tendsto (fun j => fderiv ℝ (d j).sol z) along (𝓝 (fderiv ℝ v.sol z)) ∧
            ∀ α : PressureWord.Word, α.length ≤ 5 →
              Tendsto (fun j => jet α (d j).sol z) along (𝓝 (jet α v.sol z))) := by
  obtain ⟨P,hP,patch⟩ := limit_caps w hk M hN hr ball
  refine ⟨P,hP,?_⟩
  filter_upwards [patch] with ε caps D C V U τ a x ready B m L F n p q hc hL ref floor η ξ d v
    arr zero vg old times places S Y i t₀ T X start ordered smooth bounds per repeatX lip
    pencils tm close pos excluded
  obtain ⟨y₀,first⟩ := ordered.1.earliest per smooth
  let t := T y₀
  have only (j y) (h : t = times j y) := ordered.1.first_family first h
  have ep := ready.formation.endpoints.separation.positive
  have ht : t₀ < t := (lt_add_of_pos_right _ (half_pos (pow_pos ep 50))).trans_le (bounds y₀).1
  have hpos : 0 < t := start.trans ht
  have ledges := caps ready hc hL ref floor arr zero vg old start ht (bounds y₀).2
    (first.1 i) per repeatX lip pencils tm close pos
  have all (z) (hz : 0 ≤ clock z) (before : clock z ≤ t) (miss : z ∉ contacts times places) :
      z ∈ v.dom ∧ MaterialPath.physicalDiv v z = 0 ∧ v.sol z ∈ Metric.closedBall rest c₀ ∧
      Tendsto (fun j => (d j).sol z) along (𝓝 (v.sol z)) ∧
      (0 < clock z → ContDiffAt ℝ 5 v.sol z ∧
        Tendsto (fun j => fderiv ℝ (d j).sol z) along (𝓝 (fderiv ℝ v.sol z)) ∧
        ∀ α : PressureWord.Word, α.length ≤ 5 →
          Tendsto (fun j => jet α (d j).sol z) along (𝓝 (jet α v.sol z))) := by
    let y := FullAtlas.transverse z
    let D := gap T X t (axis z) y
    have room : ∃ δ > (0:ℝ), ∀ h > (0:ℝ), clock z < ledge T X t δ h (axis z) y := by
      rcases before.eq_or_lt with eq|lt
      · have hd : 0 < D := by
          rcases (first.1 i y).eq_or_lt with atTime|after
          · have notX : axis z ≠ X y := by
              intro same
              apply miss
              refine ⟨i,y,?_⟩
              change z = event (T y) (X y) y
              rw [← show t = T y from atTime,← eq,← same]
              exact (FullAtlas.event_coordinates z).symm
            exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr atTime.le)
              (abs_pos.mpr (sub_ne_zero.mpr notX))
          exact add_pos_of_pos_of_nonneg (sub_pos.mpr after) (abs_nonneg _)
        exact ⟨D/2,half_pos hd,fun _ hh => eq.trans_lt (longer hh (half_lt_self hd))⟩
      exact ⟨1,one_pos,fun _ hh => lt.trans_le
        (le_add_of_nonneg_right (le_min hh.le (le_max_left _ _)))⟩
    obtain ⟨δ,hδ,live⟩ := room
    obtain ⟨h,hh,_,inside,values⟩ := ledges δ hδ
    have here : z ∈ MHDFourCusp.Cauchy.under (ledge T X t δ h) := ⟨hz,live h hh⟩
    exact ⟨inside here,values z here⟩
  refine ⟨t,hpos,first,only,⟨⟨hpos.le,?_⟩,?_⟩,?_,all⟩
  · intro z hz early
    refine (all z hz early.le ?_).1
    rintro ⟨j,y,rfl⟩
    change Cartesian.time 2 _ < t at early
    rw [FullAtlas.time_event] at early
    exact (not_lt_of_ge (first.1 j y)) early
  · intro b hb
    apply le_of_not_gt
    intro later
    have bad := hb.2 (event t (X y₀) y₀)
      (by change 0 ≤ Cartesian.time 2 _; rw [FullAtlas.time_event]; exact hpos.le)
      (by change Cartesian.time 2 _ < b; rw [FullAtlas.time_event]; exact later)
    exact (excluded y₀).2 bad
  intro x y
  have stamp : clock (event t x y) = t := FullAtlas.time_event _ _ _
  have hit : event t x y ∉ v.dom ↔ t = T y ∧ x = X y := by
    constructor
    · intro no
      by_contra miss
      refine no (all _ (hpos.le.trans_eq stamp.symm) stamp.le ?_).1
      rw [event_mem_iff]
      rintro ⟨j,e,loc⟩
      have eq := only j y e
      rw [eq] at e loc
      exact miss ⟨e,loc⟩
    rintro ⟨e,f⟩
    rw [e,f]
    exact (excluded y).2
  refine ⟨hit.trans ⟨fun h => ⟨rightFast,h⟩,?_⟩,hit,?_⟩
  · rintro ⟨j,e,loc⟩
    have eq := only j y e
    rw [eq] at e loc
    exact ⟨e,loc⟩
  · intro no
    obtain ⟨e,f⟩ := hit.mp no
    rw [e,f]
    exact (excluded y).1

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.limit_slice
