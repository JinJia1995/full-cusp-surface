import StrongTop
import StrongInduction
import StrongVolume

/-!
# Strong comparison in the spatial norm

The top estimate remains bounded. The first derivatives converge by
the comparison on the enlarged cell. A single spatial integration by
parts for each successive order gives convergence through order N.
Since the differences vanish outside a fixed interval, the same
estimate holds over the whole cylinder, uniformly up to time b.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory Entry SimpleWave StripNorm Chain Weights
open scoped ContDiff Topology

variable {n N : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

/-- The order parameter p includes the spatial words of length p+1.
The two indices are chosen before the time on the common interval. -/
def CylinderCauchy (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    (p : ℕ) (W : ℕ → Space n → E) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
    Integrable (fun z => spatialDensity e none p (W i) (W j) ((axes hr period hp).cylinder t z))
      (cylinderVolume hr period hp) ∧
    (∫ z, spatialDensity e none p (W i) (W j) ((axes hr period hp).cylinder t z)
      ∂cylinderVolume hr period hp) ≤ ε

set_option maxHeartbeats 2400000 in
theorem strong_low (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (sys : Branch.Symmetric A D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    (compact : IsCompact H) (safe : H ⊆ Ω) (b : ℝ) (hb : 0 ≤ b) (M : ℝ)
    (V : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (V i))
    (per : ∀ i j, Function.Periodic (V i) ((axes hr period hp).period j))
    (live : ∀ᶠ i in atTop, ∀ x, time n x ∈ Icc 0 b →
      (∀ᶠ y in 𝓝 x, equation A D (V i) y) ∧
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal n) H (V i) (time n x) M)
    (hN : 2*sob (n+1)+2 ≤ N)
    (initial : ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k,
      Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) 0 ≤ ε)
    (a : ℝ) (ha : 0 < a) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      Reg.mass e none 0 (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) t ≤ ε := by
  obtain ⟨dir,C,F,normal,law,s,hW⟩ := slab_system hr period hp sys compact safe
  obtain ⟨d,hd,run⟩ := slab_cone hr period hp b hb a ha s normal
  obtain ⟨L,hL,low⟩ := slab_uniform hr hp prof d hd M
  obtain ⟨G,hG,estimate⟩ := run L hL
  obtain ⟨k,hk⟩ := eventually_atTop.mp live
  intro ε hε
  obtain ⟨m,hm⟩ := initial d hd (ε/G) (div_pos hε hG)
  refine ⟨max k m,?_⟩
  intro i hi j hj t ht
  obtain ⟨ik,im⟩ := max_le_iff.mp hi
  obtain ⟨jk,jm⟩ := max_le_iff.mp hj
  have start := (slab_mass_order (show sob (n+1) ≤ N by omega) period d 0
    (sm i) (sm j)).trans (hm i im j jm)
  have small := mul_le_mul_of_nonneg_left start hG.le
  rw [mul_div_cancel₀ _ hG.ne'] at small
  refine (slab_mass_order (Nat.zero_le (sob (n+1))) period a t (sm i) (sm j)).trans
    ((estimate _ _ (per i) (per j) ?_ t ht).trans small)
  intro x hx hy
  obtain ⟨ui,bi⟩ := low _ (sm i) (per i) H x hy (hk i ik x hx).2
  obtain ⟨uj,bj⟩ := low _ (sm j) (per j) H x hy (hk j jk x hx).2
  exact ⟨sm i,sm j,hW.symm ▸ ui,hW.symm ▸ uj,slab_solves law (hk i ik x hx).1,
    slab_solves law (hk j jk x hx).1,fun α hα => bi α (by omega),bj⟩

set_option maxHeartbeats 3200000 in
theorem strong_comparison (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (sys : Branch.Symmetric A D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    (compact : IsCompact H) (safe : H ⊆ Ω) (b : ℝ) (hb : 0 ≤ b) (M : ℝ)
    (V : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (V i))
    (per : ∀ i j, Function.Periodic (V i) ((axes hr period hp).period j))
    (live : ∀ᶠ i in atTop, ∀ x, time n x ∈ Icc 0 b →
      (∀ᶠ y in 𝓝 x, equation A D (V i) y) ∧
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal n) H (V i) (time n x) M)
    (hN : 2*sob (n+1)+2 ≤ N)
    (initial : ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k,
      Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) 0 ≤ ε)
    (r : ℝ) (hr₀ : 0 < r)
    (out : ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ x, time n x ∈ Icc 0 b →
      r < |longitudinal n x| → V i x = V j x) :
    CylinderCauchy hr period hp (N-1) V b := by
  let a := r + 1
  have gap : r < a := lt_add_one _
  have ha := hr₀.trans gap
  have top := strong_top hr hp sys prof compact safe b hb M V sm per live hN initial a ha
  have low := strong_low hr hp sys prof compact safe b hb M V sm per live hN initial a ha
  have all := strong_induction hr hp a ha gap b V sm per (show 1 ≤ N by omega) out top low
  obtain ⟨k,hk⟩ := out
  intro ε hε
  obtain ⟨m,hm⟩ := all ε hε
  refine ⟨max k m,?_⟩
  intro i hi j hj t ht
  obtain ⟨ik,im⟩ := max_le_iff.mp hi
  obtain ⟨jk,jm⟩ := max_le_iff.mp hj
  obtain ⟨finite,eq⟩ := strong_volume hr hp a ha (t := t) (sm i) (sm j)
    (fun x hx far => hk i ik j jk x (hx.symm ▸ ht) (gap.trans far)) (N-1)
  exact ⟨finite,eq.le.trans (hm i im j jm t ht)⟩

end Cusp.Cartesian
