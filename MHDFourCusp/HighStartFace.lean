import MHDFourCusp.HighStart

/-!
# Face matching supplies a positive interval of physical prefixes

The first pressure face is compact. Equality of two germs at every
point of that face therefore gives agreement on a common interval.
The length may depend on the candidate extension. In particular the
continuation test only needs to be checked at times strictly later
than the entrance time.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.FullBoundary
open MHD MHD.Pressure Regional Set Filter Topology
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open MHD.PressureWord.TerminalTrace (through)
open MHD.PressureWord.Top (μ)
open Compression

variable {ε R ρ L δ κ M K H V G I Z J Λ A W X : ℝ} {q n n₀ : ℕ}
  {τ a x : Family → ℝ} {U : PlaneRays.Profile} {i : Family}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {B : Box} {f g : PressureRows.Chart}

/-- The right endpoint of the interval is chosen by compactness.
There is no uniform lower bound on its distance from the face. -/
theorem MatchesFace.interval (m : MatchesFace B f B g) (ht : B.start < B.stop)
    (hp : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] f.Φ) (he : g.e = f.e)
    (hu : ∀ j, Function.Periodic g.u (B.shift j))
    (hΦ : ∀ j, Function.Periodic g.Φ (B.shift j)) :
    ∃ t, ∃ h : B.start < t, t ≤ B.stop ∧ MatchesCell (through B t h.le) f g := by
  let E := {z | state g z = state f z ∧ g.Φ z = f.Φ z}
  let Q := (fun p : ℝ × PressureEnergy.Space => event p.1 p.2) ⁻¹' interior E
  have hs : ({B.start} : Set ℝ) ×ˢ Icc B.lo B.hi ⊆ Q := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    change t = B.start at ht
    subst t
    exact mem_interior_iff_mem_nhds.mpr ((m.state_germ z hz).and (hp z hz))
  have ho : IsOpen Q := isOpen_interior.preimage Box.event_cont
  obtain ⟨D,J,hD,_,h₀,hJ,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hs
  have hnear : D ∩ Icc B.start B.stop ∈ 𝓝[≥] B.start :=
    inter_mem (nhdsWithin_le_nhds (hD.mem_nhds (h₀ (mem_singleton _)))) (Icc_mem_nhdsGE ht)
  obtain ⟨t,ht,hc⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp hnear
  have h (s) (h₁ : s ∈ Icc B.start t) (z) (h₂ : z ∈ Icc B.lo B.hi) :
      ∀ᶠ y in 𝓝 (event s z), state g y = state f y ∧ g.Φ y = f.Φ y :=
    mem_interior_iff_mem_nhds.mp (hsub (show (s,z) ∈ D ×ˢ J from ⟨(hc h₁).1,hJ h₂⟩))
  exact ⟨t,ht,(hc (right_mem_Icc.mpr ht.le)).2.2,
    fun s hs z hz => (h s hs z hz).mono fun _ hp => hp.1,
    fun s hs z hz => (h s hs z hz).mono fun _ hp => hp.2,he,hu,hΦ⟩

theorem Cell.prefix_of_face (c : Cell q ρ L κ M K B u w) (ht : B.start < B.stop)
    (m : MatchesFace B (chart u w ρ) B g)
    (hp : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] (chart u w ρ).Φ)
    (he : g.e = branch i ε)
    (hu : ∀ j, Function.Periodic g.u (B.shift j))
    (hΦ : ∀ j, Function.Periodic g.Φ (B.shift j)) :
    ∃ t ∈ Ioc B.start B.stop,
      Icc B.start t ⊆ physicalPrefixes (perturbedProblem ε ξ) B g := by
  obtain ⟨t,ht,hu',mm⟩ := m.interval ht hp he hu hΦ
  have h (s) (hs : s ∈ Icc B.start t) (z) (hz : z ∈ Icc B.lo B.hi) :=
    (c.points s ⟨hs.1,hs.2.trans hu'⟩ z hz).transfer c.clock.scale.pos
      (mm.packed s hs z hz) (mm.position s hs z hz) mm.branch_eq
  refine ⟨t,⟨ht,hu'⟩,physical_previous ?_⟩
  exact ⟨ht.le,⟨fun s hs z hz => (h s hs z hz).1,fun _ _ _ _ => contDiffAt_id,hu,hΦ⟩,
    fun s hs z => ⟨u,(h s hs z z.property).2⟩⟩

variable {P : FullBoundary.Problem 2 State} {r : ℝ}

/-- Once a single physical prefix has been reached, only later
continuation tests remain. At the cutoff time itself the test is
still needed. -/
theorem Compression.progress_from (h : r ∈ physicalPrefixes P B g) :
    Progress P B g ε ↔
    ∀ t ∈ Icc r (B.start + (51/49)*ε^50), ∀ j > (0:ℝ),
      (∀ s ∈ Ico B.start t, s ∈ physicalPrefixes P B g ∧ j ≤ μ B g s) →
      ∃ u ∈ physicalPrefixes P B g, t < u := by
  constructor
  · intro h₁ t ht
    obtain ⟨hr,_⟩ := h
    exact h₁ t ⟨hr.trans ht.1,ht.2⟩
  intro h₁ t ht j hj hh
  rcases lt_or_ge t r with htr|htr
  · exact ⟨r,h,htr⟩
  exact h₁ t ⟨htr,ht.2⟩ j hj hh

/-- The continuation criterion on a canonical entrance box has
no condition at the initial time, even for a new periodic chart
matching only on the face. -/
theorem HighCell.progress_iff {hd : 0 < δ}
    (c : HighCell n q ρ δ L κ M K H V G I Z J Λ n₀ A W X (box ε (τ i) hd) u w)
    (m : MatchesFace (box ε (τ i) hd) (chart u w ρ) (box ε (τ i) hd) g)
    (hp : ∀ z ∈ Icc (box ε (τ i) hd).lo (box ε (τ i) hd).hi,
      g.Φ =ᶠ[𝓝 (event (box ε (τ i) hd).start z)] (chart u w ρ).Φ)
    (he : g.e = branch i ε)
    (hu : ∀ j, Function.Periodic g.u ((box ε (τ i) hd).shift j))
    (hΦ : ∀ j, Function.Periodic g.Φ ((box ε (τ i) hd).shift j)) :
    let b := box ε (τ i) hd
    let S := physicalPrefixes (perturbedProblem ε ξ) b g
    Progress (perturbedProblem ε ξ) b g ε ↔
      ∀ t ∈ Ioc b.start (b.start + (51/49)*ε^50), ∀ j > (0:ℝ),
        (∀ s ∈ Ico b.start t, s ∈ S ∧ j ≤ μ b g s) → ∃ u ∈ S, t < u := by
  intro b S
  have ht : b.start < b.stop := by
    change τ i - ε^50 < τ i - 7*ε^50/8
    linarith only [pow_pos c.clock.scale.pos 50]
  obtain ⟨r,hr,h⟩ := c.toCell.prefix_of_face ht m hp he hu hΦ
  constructor
  · intro h₁ t ht
    exact h₁ t ⟨ht.1.le,ht.2⟩
  intro h₁
  apply (Compression.progress_from (h (right_mem_Icc.mpr hr.1.le))).mpr
  intro t h₂
  exact h₁ t ⟨hr.1.trans_le h₂.1,h₂.2⟩

end MHDFourCusp.Terminal.EntranceCell
end
