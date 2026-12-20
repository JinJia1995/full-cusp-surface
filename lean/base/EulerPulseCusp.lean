import EulerSobolev
import EulerCompression
import EulerAmplitude

/-!
# An acoustic compression with prescribed plane lifespan

The initial speed is the integral of a nonnegative compactly supported
compression. Its derivative has minimum -A at the origin and its third
derivative there is 2A. The amplitude restriction keeps the entire simple
wave in the positive sound-speed region. The parameter A fixes the plane
lifespan before a transverse perturbation is chosen.
-/
namespace Cusp.Euler
open Cartesian Set Filter
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {κ s : ℝ}
open Strip StripNorm MeasureTheory

theorem pulse_tail (v₀ A : ℝ) :
    ∃ r : ℝ, ∀ x, r ≤ |x| → deriv (pulse v₀ A) x = 0 := by
  refine ⟨2,fun x hx => ?_⟩
  simp only [pulse_deriv,bump_vanish x hx,mul_zero]

set_option maxHeartbeats 4000000 in
theorem pulse_cusp (hn : 2 ≤ n+1) (hk : 0 < κ) (hs : s^2 = 1)
    (U : State n) {A : ℝ} (hA : 0 < A) (small : 2*A < (1+κ)*U none) :
    let w := pulse (speed κ s (U,0)) A
    let f := profile κ s U w
    ∃ Ω : Set (State n), IsOpen Ω ∧ IsCompact (closure Ω) ∧ closure Ω ⊆ states n ∧
    (∀ x, f x ∈ Ω) ∧
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ j, 0 < period j),
    let ax := axes hr period hp
    let m := cylinderVolume hr period hp
    let g₀ := f ∘ longitudinal n
    Reg.CauchyTheory ax (symbols n κ s) (C κ 0) Ω m g₀ →
    Reg.ContinuousDependence ax (symbols n κ s) (C κ 0) m g₀ Ω →
    ∃ σ : ℝ, 0 < σ ∧ σ < 1/A ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ,
    ∃ δ ξ₀ ε m₀ M₀ B₁ Lp : ℝ,
    0 < δ ∧ 0 < ξ₀ ∧ 0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B₁ ∧ 0 < Lp ∧
    ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ →
    ∀ Z : List (Fin (n+1)) → Point n → State n, WeakPerturbation N period P D₀ Z →
    (∑ α ∈ words (Fin (n+1)) (N+1), ∫ x in supportCell period P D₀, ‖Z α x‖^2) ≤ (ξ*δ)^2 →
    ∃ (T : ℝ) (V : Space n → State n), 0 < T ∧ |T-1/A| ≤ ξ/100 ∧
      (∀ j, Function.Periodic V (ax.period j)) ∧
      (∀ᵐ x ∂volume, V (spatial n x) = f (x 0) + Z [] x) ∧
      (∀ x, time n x ∈ Ico 0 T → 0 < density κ (V x none)) ∧
      (∀ x, time n x ∈ Ioo 0 T → ContDiffAt ℝ 1 V x ∧ Equations κ V x ∧ Fluid κ V x) ∧
      SingularPath ax V (1/A-τ) T ε m₀ M₀ B₁ Lp ∧
      ∃ z : Icc (lower R) (upper R period), ∃ q : ℝ, |q| ≤ B₁ ∧ ∀ G : Space n → State n,
        ContDiffAt ℝ 1 G (ax.labelLine T z q) →
        ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z q), time n x ∈ Ioo (1/A-τ) T → G x = V x) := by
  intro w f
  obtain ⟨Ω,ho,hc,safe,inside,R,hr,run⟩ :=
    sobolev hn hk hs U (pulse_smooth _ A) (pulse_compression _ hA)
      (pulse_tail _ A) (pulse_positive hk hs U hA small)
  refine ⟨Ω,ho,hc,safe,inside,R,hr,?_⟩
  intro period hp ax m g₀ lc dep
  obtain ⟨σ,hσ,ht,short⟩ := run period hp lc dep
  rw [pulse_time _ hA] at ht short
  refine ⟨σ,hσ,ht,?_⟩
  intro τ hτ bound
  obtain ⟨N₀,choose⟩ := short τ hτ bound
  refine ⟨N₀,?_⟩
  intro N hN P D₀
  obtain ⟨_,_,_,_,_,H,_,sub,_,_,_,_,_,_,δ,ξ₀,ε,m₀,M₀,B₁,Lp,hδ,hξ,hε,hm,hM,hB,hL,solve⟩ :=
    choose N hN P D₀
  refine ⟨δ,ξ₀,ε,m₀,M₀,B₁,Lp,hδ,hξ,hε,hm,hM,hB,hL,?_⟩
  intro ξ h₁ h₂ Z data size
  obtain ⟨T,V,life,err,periodic,trace,stay,eq,_,_,path,no⟩ := solve ξ h₁ h₂ Z data size
  have pos := add_pos (sub_pos.mpr (bound.trans_lt ht)) (half_pos hτ)
  refine ⟨T,V,pos.trans_le life.1,err,periodic,trace,?_,eq,path,no⟩
  intro x hx
  exact density_pos (safe (subset_closure (sub (stay x hx))))

end
end Cusp.Euler
