import EulerProblem

/-!
# A bounded state domain for the Euler Cauchy problem

We choose the domain before invoking the local theory. It contains all
states in the graph neighborhood and the segments used to modify the
plane profile. Its closure is compact and stays away from vacuum.
-/

namespace Cusp.Euler

open Cartesian Set
open scoped ContDiff

variable {n : ℕ} {κ s : ℝ} {w : ℝ → ℝ} {x₀ : ℝ}

theorem bounded_problem (hn : 2 ≤ n+1) (hk : 0 < κ) (hs : s^2 = 1) (U : State n)
    (hw : ContDiff ℝ ∞ w) (comp : Plane.Compression w x₀)
    (tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0)
    (positive : ∀ x, 0 < profile κ s U w x none) :
    ∃ Ω : Set (State n), IsOpen Ω ∧ IsCompact (closure Ω) ∧ closure Ω ⊆ states n ∧
    ∃ K : Set (Frame.Q (Fin n) (State n)),
      Nonempty (Problem (symbols n κ s) (fun _ => B n) (C κ 0) K univ
        (profile κ s U w) w x₀ Ω) := by
  obtain ⟨K, ⟨p⟩⟩ := problem hn hk hs U hw comp tail positive
  obtain ⟨X, compact, safe, project, segments⟩ :=
    Reg.compact_states p.ho (p.p.compact.image continuous_fst) p.proj
      p.wave.smooth.continuous p.stationary p.inside
  have bound : closure (interior X) ⊆ X := closure_minimal interior_subset compact.isClosed
  have sub : interior X ⊆ states n := interior_subset.trans safe
  refine ⟨interior X, isOpen_interior, compact.of_isClosed_subset isClosed_closure bound,
    bound.trans safe, K, ⟨?_⟩⟩
  exact { p with
    ho := isOpen_interior
    proj := project
    inside := segments
    hB₀ := fun z hz => p.hB₀ z (sub hz)
    pos₀ := fun z hz => p.pos₀ z (sub hz)
    sym₀ := fun z hz => p.sym₀ z (sub hz)
    hA := fun z hz => p.hA z (sub hz)
    hD := fun i z hz => p.hD i z (sub hz)
    adjA := fun z hz => p.adjA z (sub hz)
    adjD := fun i z hz => p.adjD i z (sub hz) }

end Cusp.Euler
