import MHDFourCusp.TiltedPrimalPaidRate
import MHDFourCusp.TiltedPrimalPaidPrice

/-! Sum the actual time derivatives of the value and position terms,
including the top words. All auxiliary jets are obtained from the
physical energy and the low normalized bootstrap. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart Eigen D dy)
open Divergence (dt)
open scoped ContDiff

theorem primal_positive_lengths {N : ℕ} (hN : 0 < N) (α : Word)
    (h : α ∈ Hierarchy.positive N) : 0 < α.length ∧ α.length ≤ N := by
  rcases Finset.mem_union.mp h with hl | ht
  · obtain ⟨hne,hα⟩ := Finset.mem_erase.mp hl
    exact ⟨List.length_pos_iff.mpr hne,(StripNorm.mem_lowWords.mp hα).le⟩
  · rw [StripNorm.mem_topWords.mp ht]
    exact ⟨hN,le_rfl⟩

theorem primal_paid_sum
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (e : Eigen) (K : Set Q) (N : ℕ) (m ε U C Γ : ℝ)
    (hN : 0 < N) (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hU : 1 ≤ U) (hqe : q.e = e.scaled ε)
    (ht : t dt = 1) (hy : t (dy 0) = 0)
    (hq : Smooth q (affineClock t d₀ g x))
    (hgn : g x ≠ 0) (hg₀ : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgs : ContDiffAt ℝ ∞ g x)
    (hΓ : 0 ≤ Γ)
    (hΓg : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ Γ)
    (hk : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hc : 0 ≤ C) (hC : Composition N N K U C (ValueRate.rhs (symbols e)))
    (hLow : ∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ affineClock t d₀ g) x‖ ≤ U) :
    let F := affineClock t d₀ g
    let S := pulledScaledSize q F ε N m x
    (∑ α ∈ Hierarchy.positive N, m ^ (2 * power α) *
      |D dt (fun y => ‖(pulledStateJet q F α y).1‖^2 + (pulledPositionJet q F α y)^2) x|) ≤
      ((Hierarchy.positive N).card : ℝ) * (4 * primalRateCost N (C / ε) (g x) Γ) *
        m ^ (-(1:ℝ)/2) * S^2 := by
  intro F S
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hF : ContDiffAt ℝ ∞ F x :=
    (contDiffAt_id.add ((t.contDiff.contDiffAt.mul
      (hgs.sub contDiffAt_const)).smul contDiffAt_const)).add contDiffAt_const
  have hz := hq.packed.comp x hF
  have hΦ := hq.graph.comp x hF
  obtain ⟨hR,hRB⟩ := primal_native_rate q F x e K N m ε U C hm hmin hJ he he₁ hU hqe
    hz hk hr hC hLow
  let X := 4 * primalRateCost N (C / ε) (g x) Γ * m ^ (-(1:ℝ)/2) * S^2
  refine (Finset.sum_le_sum (g := fun _ => X) ?_).trans_eq ?_
  · intro α hα
    obtain ⟨ha,hn⟩ := primal_positive_lengths hN α hα
    have hb := primal_source_size q t d₀ g x α N m ε Γ (C/ε) hm hmin hJ hΓ
      (div_nonneg hc he.le) ha hn ht hy hq hgn hg₀ hgs hR hΓg hRB
    have hu := primal_jet_size q F x α N ε m hm (hm.le.trans hmin) ha hn hz hΦ
    exact primal_price hm hmin hS (norm_nonneg _) (primal_density_derivative hz hΦ α) hu hb
  · rw [Finset.sum_const,nsmul_eq_mul]
    unfold X
    ring

/-- The compact composition constant can be chosen before the amplitude,
the spacing, the clock, and the chart. Only the explicit price depends
on the amplitude and on the prescribed clock. -/
theorem primal_paid_actual
    (e : Eigen) (K : Set Q) (N : ℕ) (U : ℝ)
    (hN : 0 < N) (hU : 1 ≤ U) (hK : IsCompact K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (m ε : ℝ),
      0 < m → m ≤ q.J (affineClock t d₀ g x) → q.J (affineClock t d₀ g x) ≤ 1 →
      0 < ε → ε ≤ 1 → q.e = e.scaled ε → t dt = 1 → t (dy 0) = 0 →
      Smooth q (affineClock t d₀ g x) → g x ≠ 0 →
      (∀ᶠ y in 𝓝 x, D dt g y = 0) → ContDiffAt ℝ ∞ g x →
      LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K →
      (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
        m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ affineClock t d₀ g) x‖ ≤ U) →
      let F := affineClock t d₀ g
      let S := pulledScaledSize q F ε N m x
      (∑ α ∈ Hierarchy.positive N, m ^ (2 * power α) *
        |D dt (fun y => ‖(pulledStateJet q F α y).1‖^2 + (pulledPositionJet q F α y)^2) x|) ≤
        ((Hierarchy.positive N).card : ℝ) *
          (4 * primalRateCost N (C / ε) (g x) (primalClockJets g x N)) *
          m ^ (-(1:ℝ)/2) * S^2 := by
  obtain ⟨C,hc,hC⟩ := primal_composition e K N U hK hr hU
  refine ⟨C,hc,?_⟩
  intro q t d₀ g x m ε hm hmin hJ he he₁ hqe ht hy hq hgn hg₀ hgs hk hLow
  obtain ⟨hΓ,hΓg⟩ := primal_clock_jets g x N
  exact primal_paid_sum q t d₀ g x e K N m ε U C _ hN hm hmin hJ he he₁ hU hqe ht hy
    hq hgn hg₀ hgs hΓ hΓg hk hr hc hC hLow

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
