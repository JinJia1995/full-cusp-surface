import FiniteCusp

/-!
# Propagating estimates on intervals before the limiting time

On a fixed closed interval a positive step size gives a finite covering.
For a variable sequence of lifespans, first fix the desired end time.
Eventually all the remaining lifespans on this interval exceed half the
gap to the limiting time. The resulting common bound supplies one step
size for the whole interval.
-/
namespace Cusp.Reg
open Set Filter
open scoped Topology

theorem propagate (s r ρ : ℝ) (hρ : 0 < ρ) (P Q : ℝ → Prop) (start : P s)
    (step : ∀ u ∈ Icc s r, P u → ∀ v ∈ Icc u (min r (u+ρ)), P v ∧ Q v) :
    ∀ v ∈ Icc s r, P v ∧ Q v := by
  have reach (m : ℕ) : ∀ v ∈ Icc s r, v ≤ s + m*ρ → P v ∧ Q v := by
    induction m with
    | zero =>
      intro v hv h
      have first : v ≤ s := by simpa using h
      exact step s ⟨le_rfl,hv.1.trans hv.2⟩ start v
        ⟨hv.1,le_min hv.2 (first.trans (le_add_of_nonneg_right hρ.le))⟩
    | succ m ih =>
      intro v hv h
      rcases le_total v (s + m*ρ) with before|after
      · exact ih v hv before
      have hu : s + m*ρ ∈ Icc s r :=
        ⟨le_add_of_nonneg_right (by positivity),after.trans hv.2⟩
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc] at h
      exact step _ hu (ih _ hu le_rfl).1 v ⟨after,le_min hv.2 h⟩
  obtain ⟨m,hm⟩ := exists_nat_gt ((r-s)/ρ)
  intro v hv
  exact reach m v hv (hv.2.trans (by linarith only [(div_lt_iff₀ hρ).mp hm]))

theorem propagate_below {s T : ℝ} {Tᵢ : ℕ → ℝ} (times : ∀ r < T, ∀ᶠ i in atTop, r < Tᵢ i)
    {c : ℝ} (hc : 0 < c) (P Q : ℝ → Prop) (H : ℕ → ℝ → ℝ → Prop)
    (bounds : ∀ j : ℝ, 0 < j → ∃ B : ℝ, ∀ i, ∀ v ∈ Ico s (Tᵢ i),
      j ≤ c*(Tᵢ i-v) → H i v B)
    (start : P s)
    (step : ∀ B : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ u ∈ Ico s T,
      (∀ᶠ i in atTop, H i u B) → P u → ∀ v ∈ Icc u (u+ρ),
      (∀ᶠ i in atTop, v < Tᵢ i) → P v ∧ Q v) :
    ∀ v ∈ Ico s T, P v ∧ Q v := by
  intro r hr
  let gap := (T-r)/2
  have positive : 0 < gap := half_pos (sub_pos.mpr hr.2)
  have near : r+gap < T := by unfold gap; linarith only [hr.2]
  have late : ∀ᶠ i in atTop, r+gap < Tᵢ i := times _ near
  obtain ⟨B,bound⟩ := bounds (c*gap) (mul_pos hc positive)
  obtain ⟨ρ,hρ,advance⟩ := step B
  have localStep (u : ℝ) (hu : u ∈ Icc s r) (init : P u) :
      ∀ v ∈ Icc u (min r (u+ρ)), P v ∧ Q v := by
    have good : ∀ᶠ i in atTop, H i u B := by
      filter_upwards [late] with i hi
      have space : u+gap < Tᵢ i := (add_le_add_right hu.2 gap).trans_lt hi
      apply bound i u ⟨hu.1,(lt_add_of_pos_right u positive).trans space⟩
      exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr space.le) hc.le
    intro v hv
    obtain ⟨endTime,within⟩ := le_min_iff.mp hv.2
    exact advance u ⟨hu.1,hu.2.trans_lt hr.2⟩ good init v ⟨hv.1,within⟩
      (times _ (endTime.trans_lt hr.2))
  exact propagate s r ρ hρ P Q start localStep r ⟨hr.1,le_rfl⟩

theorem propagate_before {s T : ℝ} {Tᵢ : ℕ → ℝ} (times : Tendsto Tᵢ atTop (𝓝 T))
    {c : ℝ} (hc : 0 < c) (P Q : ℝ → Prop) (H : ℕ → ℝ → ℝ → Prop)
    (bounds : ∀ j : ℝ, 0 < j → ∃ B : ℝ, ∀ i, ∀ v ∈ Ico s (Tᵢ i),
      j ≤ c*(Tᵢ i-v) → H i v B)
    (start : P s)
    (step : ∀ B : ℝ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ u ∈ Ico s T,
      (∀ᶠ i in atTop, H i u B) → P u → ∀ v ∈ Icc u (u+ρ),
      (∀ᶠ i in atTop, v < Tᵢ i) → P v ∧ Q v) :
    ∀ v ∈ Ico s T, P v ∧ Q v := by
  exact propagate_below (fun _ hr => times.eventually (lt_mem_nhds hr)) hc P Q H bounds start step

end Cusp.Reg
