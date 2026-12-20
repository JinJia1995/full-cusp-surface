import TerminalPeriodicGradient

namespace Cusp.Cartesian
open Set Chain
open Cusp.TerminalUpgrade
open scoped BigOperators

/-- The exact physical first gradient-singular set on the periodic cover.
The closed chart gives the geometric inputs; the exterior comparison is
used only where the chart does not reach. -/
theorem spatialGradSize_singular_iff
    {n : ℕ} {R : ℝ} (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ → Icc (lower R) (upper R period) → Space n}
    {P₀ : Icc (lower R) (upper R period) → Space n}
    {J : ℝ → Icc (lower R) (upper R period) → ℝ}
    {J₀ : Icc (lower R) (upper R period) → ℝ} {V : Space n → E}
    {t₀ T p d C : ℝ} (ht : t₀ < T) (hd : 0 < d) (hC : 0 ≤ C)
    (per : ∀ i, Function.Periodic V ((axes hr period hp).period i))
    (contP : Continuous P₀) (contJ : Continuous J₀) (nonneg : ∀ z, 0 ≤ J₀ z)
    (limP : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T, ∀ z,
      dist (P t z) (P₀ z) < ε)
    (limJ : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T, ∀ z,
      |J t z - J₀ z| < ε)
    (scaled : ∀ t ∈ Ioo t₀ T, ∀ z, 0 < J t z ∧
      ∀ j : Fin (n+1), J t z * ‖directional e (some j) V (P t z)‖ ≤ C)
    (core : ∀ t ∈ Ioo t₀ T, ∀ u : ℝ × Icc (lower R) (upper R period),
      |u.1-p| ≤ 5*d/2 → (axes hr period hp).cylinder t u ∈ range (P t))
    (exterior : ∀ a > 0, ∃ B : ℝ, ∀ x, time n x ∈ Ioo t₀ T →
      |longitudinal n x| ≤ a → 2*d < |longitudinal n x-p| → spatialGradSize V x ≤ B)
    (forward : ∀ z, J₀ z = 0 →
      PhysicalGradientSingular (time n) (fun x => ‖directional e (some 0) V x‖) T (P₀ z))
    (x : Space n) :
    PhysicalGradientSingular (time n) (spatialGradSize V) T x ↔
      ∃ (z : Icc (lower R) (upper R period)) (m : Fin n → ℤ),
        J₀ z = 0 ∧ P₀ z + latticeShift period m = x := by
  have pg (i) := spatialGradSize_periodic (per i)
  constructor
  · apply reverse_inclusion_periodic hr period hp ht hd
      (C := (n+1:ℝ)*C) (by positivity) pg contP contJ nonneg limP limJ ?_ core exterior
    intro t ht z
    calc
      J t z * spatialGradSize V (P t z) ≤ ∑ _ : Fin (n+1), C := by
        rw [spatialGradSize,Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _ => (scaled t ht z).2 j)
      _ = (n+1:ℝ)*C := by simp
  · rintro ⟨z,m,hz,rfl⟩
    apply periodic_physicalGradientSingular period m (latticeShift_periodic hr hp pg m)
    intro r hr' δ hδ B
    obtain ⟨y,hy,ht',hb⟩ := forward z hz r hr' δ hδ B
    exact ⟨y,hy,ht',hb.trans_le (spatialGradSize_ge_longitudinal V y)⟩

end Cusp.Cartesian

#print axioms Cusp.Cartesian.spatialGradSize_singular_iff
