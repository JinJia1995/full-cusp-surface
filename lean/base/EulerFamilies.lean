import EulerSpectrum
import EulerTransport

/-!
# The characteristic families of isentropic Euler

In spatial dimension n + 1, the transport eigenspace has dimension n.
When n ≥ 1 it contributes a speed strictly between the two simple
acoustic speeds. Thus the acoustic families have indices 1 and n + 2
when the speeds are counted with multiplicity.
-/
namespace Cusp.Euler

variable {n : ℕ} {κ s : ℝ}

theorem acoustic_finrank (hk : 0 < κ) (hs : s^2 = 1)
    (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none) :
    Module.finrank ℝ (LinearMap.ker (matrix κ s p).toLinearMap) = 1 := by
  rw [kernel_eq hk hs p hp]
  apply finrank_span_singleton
  intro h
  have label := normalized hs κ p
  rw [h, map_zero] at label
  exact zero_ne_one label

theorem speed_zero (κ : ℝ) (p : State n × (Fin n → ℝ)) :
    speed κ 0 p = drift p := by
  simp [speed, drift]

theorem transport_eigenvalue (hn : 1 ≤ n) (hk : 0 < κ)
    (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none) :
    Eigenvalue κ p (drift p) := by
  let i : Fin n := ⟨0, hn⟩
  let v := transportMode p.2 (fun _ => 1)
  have nonzero : v ≠ 0 := by
    intro h
    have coordinate : v (some i.succ) = 0 := by rw [h, PiLp.zero_apply]
    exact one_ne_zero coordinate
  have tangent := (transport_kernel hk p hp v).mpr ⟨rfl, rfl⟩
  rw [← speed_zero κ p, eigenvalue_speed_iff]
  exact ⟨v, nonzero, LinearMap.mem_ker.mp tangent⟩

theorem spectrum_iff (hn : 1 ≤ n) (hk : 0 < κ)
    (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none) (μ : ℝ) :
    Eigenvalue κ p μ ↔ μ = speed κ (-1) p ∨ μ = drift p ∨ μ = speed κ 1 p := by
  refine ⟨spectral_cases hk p hp, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact acoustic_eigenvalue hk (s := -1) (by norm_num) p hp
  · exact transport_eigenvalue hn hk p hp
  · exact acoustic_eigenvalue hk (s := 1) (by norm_num) p hp

theorem families (hn : 1 ≤ n) (hk : 0 < κ)
    (p : State n × (Fin n → ℝ)) (hp : 0 < p.1 none) :
    (∀ μ : ℝ, Eigenvalue κ p μ ↔ μ = speed κ (-1) p ∨ μ = drift p ∨ μ = speed κ 1 p) ∧
    speed κ (-1) p < drift p ∧ drift p < speed κ 1 p ∧
    Module.finrank ℝ (LinearMap.ker (matrix κ (-1) p).toLinearMap) = 1 ∧
    Module.finrank ℝ (LinearMap.ker (matrix κ 0 p).toLinearMap) = n ∧
    Module.finrank ℝ (LinearMap.ker (matrix κ 1 p).toLinearMap) = 1 := by
  obtain ⟨lo, hi⟩ := spectral_order hk p hp
  exact ⟨spectrum_iff hn hk p hp, lo, hi,
    acoustic_finrank hk (s := -1) (by norm_num) p hp,
    transport_finrank hk p hp, acoustic_finrank hk (s := 1) (by norm_num) p hp⟩

end Cusp.Euler
