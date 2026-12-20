import FullCuspJoint
import FullCuspProfiles

/-!
# Longitudinal Hölder continuity on the physical tube

The inverse is defined on the closed image of the amplitude interval.
We put the whole physical tube inside that image, including its top.
There the inverse still takes values in the open amplitude interval,
so the extended state is a limit from the full incoming domain.
-/

namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian FullBoundary
open scoped Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : g.Geometry) (h : g.Covered)

/-- We cube the estimates to express exponent one third. The constants
are explicit so that one pair works for every perturbation. -/
structure PaperHolder (t₀ ρ k C : ℝ) : Prop where
  inclusion : ∀ y, ∀ t ∈ Icc t₀ (T h y), ∀ x, |x - G.X h y t| ≤ ρ →
    event t x y ∈ G.slab h
  incoming : ∀ y, ∀ t ∈ Ico t₀ (T h y), ∀ x, |x - G.X h y t| ≤ ρ →
    G.extension h (event t x y) = field h (event t x y)
  roof : ∀ y x, |x - (chart h).location y| ≤ ρ →
    let p := event (T h y) x y
    Tendsto (field h) (𝓝[below (T h)] p) (𝓝 (G.extension h p))
  holder : ∀ y, ∀ t ∈ Icc t₀ (T h y), ∀ x z,
    |x - G.X h y t| ≤ ρ → |z - G.X h y t| ≤ ρ →
    let p := event t x y
    let q := event t z y
    k/24 * |G.label h p - G.label h q|^3 ≤ |x-z| ∧
    k/24 * ‖G.extension h p - G.extension h q‖^3 ≤ C^3 * |x-z|
  physical : ∀ y, ∀ t ∈ Ico t₀ (T h y), ∀ x z,
    |x - G.X h y t| ≤ ρ → |z - G.X h y t| ≤ ρ →
    k/24 * ‖field h (event t x y) - field h (event t z y)‖^3 ≤ C^3 * |x-z|

theorem paper_holder_of_margin {η t₀ ρ : ℝ} (edge : G.Margin η)
    (start : ∀ y, T h y - G.duration η ≤ t₀) (small : ρ < G.radius η) :
    G.PaperHolder h t₀ ρ G.k g.C := by
  have top (y : Y 2) (x : ℝ) (hx : |x - (chart h).location y| ≤ ρ) :
      ∃ a ∈ Ioo (-G.r) G.r, pos h 0 (T h y) y a = x := by
    obtain ⟨a,ha,eq⟩ := G.terminal_range h edge y _ (hx.trans_lt small)
    exact ⟨a,ha,eq.trans (add_sub_cancel _ _)⟩
  have mem (y : Y 2) (t : ℝ) (ht : t ∈ Icc t₀ (T h y)) (x : ℝ)
      (hx : |x - G.X h y t| ≤ ρ) : event t x y ∈ G.slab h := by
    rcases ht.2.eq_or_lt with eq | lt
    · subst t
      rw [G.end_position] at hx
      obtain ⟨a,ha,rfl⟩ := top y x hx
      exact G.slab_event (early h y _ (final_mem h y)) (Ioo_subset_Icc_self ha)
    · have time : t ∈ Ico (T h y - G.duration η) (T h y) :=
        ⟨(start y).trans ht.1,lt⟩
      obtain ⟨a,ha,rfl⟩ := G.tube_inverse edge time (hx.trans small.le)
      exact G.slab_event (early h y t (Ioo_subset_Icc_self (G.near time))) ha
  have actual (y : Y 2) (t : ℝ) (ht : t ∈ Ico t₀ (T h y)) (x : ℝ)
      (hx : |x - G.X h y t| ≤ ρ) :
      G.extension h (event t x y) = field h (event t x y) := by
    have ins := mem y t (Ico_subset_Icc_self ht) x hx
    apply G.extension_actual ins
    exact ⟨g.start.le.trans ins.1.1,by rw [time_event,transverse_event]; exact ht.2⟩
  refine ⟨mem,actual,?_,?_,?_⟩
  · intro y x hx
    obtain ⟨a,ha,rfl⟩ := top y x hx
    dsimp only
    rw [G.extension_value (early h y _ (final_mem h y)) (Ioo_subset_Icc_self ha)]
    exact G.state_limit h ha y
  · intro y t ht x z hx hz
    exact G.holder h (mem y t ht x hx) (mem y t ht z hz)
  · intro y t ht x z hx hz
    rw [← actual y t ht x hx,← actual y t ht z hz]
    have tc := Ico_subset_Icc_self ht
    exact (G.holder h (mem y t tc x hx) (mem y t tc z hz)).2

end
end Cusp.FullAtlas.Cuts.Geometry

namespace Cusp.FullClock
open Set Cartesian FullAtlas FullAtlas.Cuts SimpleWave Branch
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ} {g : Setup A D B Ω f w x₀ ℓ}
  {N : ℕ} {center radius τ K ν C : ℝ}
  {b : FrameData g N center radius τ} {J : Init E}

theorem Foliation.paper_holder (s : Foliation b J K ν C) (hτ : 0 < τ)
    (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) {t₀ ρ : ℝ}
    (start : ∀ y, T s.covered y - (s.geometry hτ hT tight).duration
      (g.ref.lower*(g.win.r/2)^2/2) ≤ t₀)
    (small : ρ < g.win.m/2/2/3 *
      (Real.sqrt ((g.ref.lower*(g.win.r/2)^2/2)/(g.win.M+g.win.m/2)))^3) :
    (s.geometry hτ hT tight).PaperHolder s.covered t₀ ρ (g.win.m/2) C := by
  let G := s.geometry hτ hT tight
  have edge : G.Margin (g.ref.lower*(g.win.r/2)^2/2) :=
    s.matchData.margin G rfl hτ hT s.narrow tight s.small
  have result := G.paper_holder_of_margin s.covered edge start small
  rw [s.chartBound] at result
  exact result

end
end Cusp.FullClock

#print axioms Cusp.FullClock.Foliation.paper_holder
