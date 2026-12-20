import TerminalCubicExact
import TerminalFiberJets
import TerminalCubicInverse
import TerminalCubicMonotone
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace Cusp.TerminalUpgrade

open Set Filter Asymptotics
open scoped Topology

/-- The actual coefficient of the terminal cusp follows from the terminal
longitudinal jets and a continuous local choice of inverse. Vanishing of J_a
is deduced from positivity of J and its vanishing at the center. -/
theorem exact_profile_of_terminal_jets {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) (hcI : Convex ℝ I)
    {a : ℝ} (ha : a ∈ I) {P : ℕ → ℝ → ℝ} {U : ℕ → ℝ → E}
    (pcont : ∀ j ≤ 4, ContinuousOn (P j) I)
    (pderiv : ∀ j < 4, ∀ x ∈ I, HasDerivAt (P j) (P (j+1) x) x)
    (ucont : ∀ j ≤ 2, ContinuousOn (U j) I)
    (uderiv : ∀ j < 2, ∀ x ∈ I, HasDerivAt (U j) (U (j+1) x) x)
    (hnonneg : ∀ x ∈ I, 0 ≤ P 1 x) (hzero : P 1 a = 0)
    (hcurv : 0 < P 3 a) {inv : ℝ → ℝ} {V : ℝ → E}
    (hinv : Tendsto inv (𝓝 0) (𝓝 a))
    (hP : ∀ᶠ h in 𝓝 0, h = P 0 (inv h) - P 0 a)
    (hU : ∀ᶠ h in 𝓝 0, V h = U 0 (inv h)) :
    (fun h => V h - U 0 a -
      signedCbrt h • (signedCbrt (6 / P 3 a) • U 1 a)) =O[𝓝 0]
      (fun h => |h| ^ (2/3 : ℝ)) := by
  have hmin : IsLocalMin (P 1) a := by
    filter_upwards [hI.mem_nhds ha] with x hx
    simpa only [hzero] using hnonneg x hx
  have hfirst : P 2 a = 0 := hmin.hasDerivAt_eq_zero (pderiv 1 (by decide) a ha)
  have pos : 0 < P 3 a / 6 := by positivity
  have hr := state_cubic_bigO (R := U 1 a) pos hinv hP hU
    (Cusp.TerminalFiber.position_cubic_remainder hI hcI ha pcont pderiv hzero hfirst)
    (Cusp.TerminalFiber.state_linear_remainder hI hcI ha ucont uderiv)
  simpa only [one_div_div, one_mul] using hr

 /-- The physical trace has the exact two-sided cusp expansion. The inverse
is produced from the terminal jets, not assumed. -/
theorem exact_profile_of_terminal_chart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} (hI : IsOpen I) (hcI : Convex ℝ I)
    {a : ℝ} (ha : a ∈ I) {P : ℕ → ℝ → ℝ} {U : ℕ → ℝ → E}
    (pcont : ∀ j ≤ 4, ContinuousOn (P j) I)
    (pderiv : ∀ j < 4, ∀ x ∈ I, HasDerivAt (P j) (P (j+1) x) x)
    (ucont : ∀ j ≤ 2, ContinuousOn (U j) I)
    (uderiv : ∀ j < 2, ∀ x ∈ I, HasDerivAt (U j) (U (j+1) x) x)
    (hnonneg : ∀ x ∈ I, 0 ≤ P 1 x) (hzero : P 1 a = 0)
    (hcurv : 0 < P 3 a) {V : ℝ → E}
    (pullback : ∀ x ∈ I, V (P 0 x) = U 0 x) :
    (fun h => V (P 0 a + h) - U 0 a -
      signedCbrt h • (signedCbrt (6 / P 3 a) • U 1 a)) =O[𝓝 0]
      (fun h => |h| ^ (2/3 : ℝ)) := by
  have hmin : IsLocalMin (P 1) a := by
    filter_upwards [hI.mem_nhds ha] with x hx
    simpa only [hzero] using hnonneg x hx
  have hfirst : P 2 a = 0 := hmin.hasDerivAt_eq_zero (pderiv 1 (by decide) a ha)
  obtain ⟨l,r,hl,hr,subset,hcont,hmono⟩ := terminal_strictMono_near_cubic hI ha
    (pderiv 0 (by decide)) (pderiv 1 (by decide)) (pderiv 2 (by decide))
    (pcont 3 (by decide) a ha) hzero hfirst hcurv
  obtain ⟨inv,mem,lim,eq⟩ := terminal_inverse_selector hl hr hcont hmono
  refine exact_profile_of_terminal_jets hI hcI ha pcont pderiv ucont uderiv
    hnonneg hzero hcurv lim eq ?_
  filter_upwards [eq] with h hh
  have hx : P 0 a + h = P 0 (inv h) := by linarith only [hh]
  rw [hx]
  exact pullback _ (subset (mem h))

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.exact_profile_of_terminal_jets

#print axioms Cusp.TerminalUpgrade.exact_profile_of_terminal_chart
