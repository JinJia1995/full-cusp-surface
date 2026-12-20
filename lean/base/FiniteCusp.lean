import PointwiseCusp

/-!
# Stability of the physical gradient bounds under approximation

Fix a time strictly below the limiting lifespan and a physical point
strictly inside the limiting tube. Eventually the approximating solution
exists at this time and the point lies in its tube. Both inequalities
can therefore be passed to the limit at this fixed point. We evaluate
the estimate on the limiting path only after taking the limit. In
particular, no convergence of gradients at moving points is needed.
-/
namespace Cusp.StripNorm
open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The two physical gradient estimates in a tube about a single path. -/
def CuspBounds (t₀ T ρ m M : ℝ) (X : ℝ → ℝ) (H : ℝ → ℝ → E) : Prop :=
  ∀ t ∈ Ico t₀ T, ∀ x : ℝ, |x-X t| ≤ ρ →
    m/(T-t + |x-X t|^((2:ℝ)/3)) ≤ ‖H t x‖ ∧
    ‖H t x‖ ≤ M/(T-t + |x-X t|^((2:ℝ)/3))

variable {t₀ T ρ m M : ℝ} {X : ℝ → ℝ} {H : ℝ → ℝ → E}
  {Tᵢ : ℕ → ℝ} {Xᵢ : ℕ → ℝ → ℝ} {Hᵢ : ℕ → ℝ → ℝ → E}

/-- Use the product estimates in the conclusion of the smooth cusp theorem. -/
theorem CuspBounds.of_scaled
    (scaled : ∀ t ∈ Ico t₀ T, ∀ x : ℝ, |x-X t| ≤ ρ →
      m ≤ (T-t + |x-X t|^((2:ℝ)/3))*‖H t x‖ ∧
        (T-t + |x-X t|^((2:ℝ)/3))*‖H t x‖ ≤ M) :
    CuspBounds t₀ T ρ m M X H := by
  intro t ht x hx
  have pos : 0 < T-t + |x-X t|^((2:ℝ)/3) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm ‖H t x‖]
  exact scaled t ht x hx

/-- Every strictly smaller radius is admissible. The constants are unchanged. -/
theorem CuspBounds.limit {r : ℝ} (hr : r < ρ)
    (times : Tendsto Tᵢ atTop (𝓝 T))
    (paths : ∀ t ∈ Ico t₀ T, Tendsto (fun i => Xᵢ i t) atTop (𝓝 (X t)))
    (jets : ∀ t ∈ Ico t₀ T, ∀ x, Tendsto (fun i => Hᵢ i t x) atTop (𝓝 (H t x)))
    (uniform : ∀ i, CuspBounds t₀ (Tᵢ i) ρ m M (Xᵢ i) (Hᵢ i)) :
    CuspBounds t₀ T r m M X H := by
  intro t ht x hx
  have dx : Tendsto (fun i => |x-Xᵢ i t|) atTop (𝓝 |x-X t|) :=
    ((tendsto_const_nhds (x := x)).sub (paths t ht)).abs
  have den : Tendsto (fun i => Tᵢ i-t + |x-Xᵢ i t|^((2:ℝ)/3)) atTop
      (𝓝 (T-t + |x-X t|^((2:ℝ)/3))) :=
    (times.sub tendsto_const_nhds).add (dx.rpow_const (Or.inr (by norm_num)))
  have pos : 0 < T-t + |x-X t|^((2:ℝ)/3) :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2) (Real.rpow_nonneg (abs_nonneg _) _)
  have estimates : ∀ᶠ i in atTop,
      m/(Tᵢ i-t + |x-Xᵢ i t|^((2:ℝ)/3)) ≤ ‖Hᵢ i t x‖ ∧
      ‖Hᵢ i t x‖ ≤ M/(Tᵢ i-t + |x-Xᵢ i t|^((2:ℝ)/3)) := by
    filter_upwards [times.eventually (lt_mem_nhds ht.2),
      dx.eventually (gt_mem_nhds (hx.trans_lt hr))] with i hi hi'
    exact uniform i t ⟨ht.1,hi⟩ x hi'.le
  have grad := (jets t ht x).norm
  exact ⟨le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := m)).div den pos.ne') grad
      (estimates.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto grad ((tendsto_const_nhds (x := M)).div den pos.ne')
      (estimates.mono fun _ h => h.2)⟩

theorem CuspBounds.diverges (bounds : CuspBounds t₀ T ρ m M X H)
    (hT : t₀ < T) (hρ : 0 ≤ ρ) (hm : 0 < m) :
    Tendsto (fun t => ‖H t (X t)‖) (𝓝[<] T) atTop := by
  apply tendsto_atTop.mpr
  intro C
  have small : Tendsto (fun t => C*(T-t)) (𝓝[<] T) (𝓝 0) := by
    have h : Tendsto (fun t => C*(T-t)) (𝓝[<] T) (𝓝 (C*(T-T))) :=
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.continuousWithinAt
    simpa using h
  filter_upwards [Ico_mem_nhdsLT hT,small.eventually (gt_mem_nhds hm)] with t ht hc
  have lower := (bounds t ht (X t) (by simpa using hρ)).1
  rw [sub_self,abs_zero,Real.zero_rpow (by norm_num : (2:ℝ)/3 ≠ 0),add_zero] at lower
  exact ((le_div_iff₀ (sub_pos.mpr ht.2)).mpr hc.le).trans lower

/-- Transfer the smooth estimates and deduce blowup along the limiting path. -/
theorem finite_cusp (hT : t₀ < T) (hρ : 0 < ρ) (hm : 0 < m) (_hM : 0 < M)
    (times : Tendsto Tᵢ atTop (𝓝 T))
    (paths : ∀ t ∈ Ico t₀ T, Tendsto (fun i => Xᵢ i t) atTop (𝓝 (X t)))
    (jets : ∀ t ∈ Ico t₀ T, ∀ x, Tendsto (fun i => Hᵢ i t x) atTop (𝓝 (H t x)))
    (uniform : ∀ i, CuspBounds t₀ (Tᵢ i) ρ m M (Xᵢ i) (Hᵢ i)) :
    CuspBounds t₀ T (ρ/2) m M X H ∧
      Tendsto (fun t => ‖H t (X t)‖) (𝓝[<] T) atTop := by
  have bounds := CuspBounds.limit (half_lt_self hρ) times paths jets uniform
  exact ⟨bounds,bounds.diverges hT (half_pos hρ).le hm⟩

end Cusp.StripNorm
