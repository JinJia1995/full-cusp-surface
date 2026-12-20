import TerminalExactProfile
import TerminalPhysicalTrace

namespace Cusp.TerminalUpgrade
open Set Filter Asymptotics
open scoped Topology

/-- Inversion is performed on the terminal *position*, but the expanded
state is the left limit at a fixed physical position of the actual solution. -/
theorem exact_cusp_left_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) {a : ℝ} (ha : a ∈ I)
    {P : ℕ → ℝ → ℝ} {U : ℕ → ℝ → E}
    (pcont : ∀ j ≤ 4, ContinuousOn (P j) I)
    (pderiv : ∀ j < 4, ∀ x ∈ I, HasDerivAt (P j) (P (j+1) x) x)
    (ucont : ∀ j ≤ 2, ContinuousOn (U j) I)
    (uderiv : ∀ j < 2, ∀ x ∈ I, HasDerivAt (U j) (U (j+1) x) x)
    (hn : ∀ x ∈ I, 0 ≤ P 1 x) (hz : P 1 a = 0) (hc : 0 < P 3 a)
    {T : ℝ} {Φ : ℝ → ℝ → ℝ} {ST V : ℝ → ℝ → E}
    (limΦ : TendstoUniformlyOn Φ (P 0) (𝓝[<] T) I)
    (limS : TendstoUniformlyOn ST (U 0) (𝓝[<] T) I)
    (mono : ∀ᶠ t in 𝓝[<] T, MonotoneOn (Φ t) I)
    (continuous : ∀ᶠ t in 𝓝[<] T, ContinuousOn (Φ t) I)
    (pullback : ∀ᶠ t in 𝓝[<] T, ∀ p ∈ I, V t (Φ t p) = ST t p) :
    ∃ H : ℝ → E,
      (∀ᶠ h in 𝓝 (0:ℝ), Tendsto (fun t => V t (P 0 a+h)) (𝓝[<] T) (𝓝 (H h))) ∧
      (fun h => H h - U 0 a -
        signedCbrt h • (signedCbrt (6 / P 3 a) • U 1 a)) =O[𝓝 0]
        (fun h => |h| ^ (2/3 : ℝ)) := by
  have hmin : IsLocalMin (P 1) a := by
    filter_upwards [hI.mem_nhds ha] with x hx
    simpa only [hz] using hn x hx
  have hfirst : P 2 a = 0 := hmin.hasDerivAt_eq_zero (pderiv 1 (by decide) a ha)
  obtain ⟨l,r,hl,hr,hsub,cont,strict⟩ := terminal_strictMono_near_cubic hI ha
    (pderiv 0 (by decide)) (pderiv 1 (by decide)) (pderiv 2 (by decide))
    (pcont 3 (by decide) a ha) hz hfirst hc
  obtain ⟨inv,mem,lim,eq⟩ := terminal_inverse_selector hl hr cont strict
  let H := fun h => U 0 (inv h)
  refine ⟨H,?_,?_⟩
  · filter_upwards [eq,lim.eventually (Ioo_mem_nhds hl hr)] with h hh hloc
    have HP : P 0 (inv h) = P 0 a + h := by linarith only [hh]
    exact state_trace_at_fixed_position hloc.1 hloc.2 strict HP
      (limΦ.mono hsub) (limS.mono hsub) ((ucont 0 (by decide)).mono hsub)
      (mono.mono fun _ hm => hm.mono hsub) (continuous.mono fun _ hc' => hc'.mono hsub)
      (pullback.mono fun _ he p hp => he p (hsub hp))
  · exact exact_profile_of_terminal_jets hI hIc ha pcont pderiv ucont uderiv hn hz hc
      lim eq (Eventually.of_forall fun _ => rfl)

end Cusp.TerminalUpgrade
#print axioms Cusp.TerminalUpgrade.exact_cusp_left_trace
