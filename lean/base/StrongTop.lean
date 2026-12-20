import StrongRaise

/-!
# Uniform bounds at the full initial order

The mass parameter N counts spatial derivatives through order N+1.
Comparing two varying solutions at this order would require N+2
bounded derivatives of the second solution. We use one fixed smooth
solution as the second field in both comparisons. The resulting
estimate is uniform in both indices on each strict time interval.
It gives a bound at order N+1. Convergence at lower orders can then
be proved by interpolation.
-/
namespace Cusp.Cartesian
open Set Filter SimpleWave StripNorm Weights
open scoped ContDiff Topology

variable {n N : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E]

/-- Both masses on the right use the same reference in the second slot. -/
theorem slab_mass_pair [NormedSpace ℝ E] (N : ℕ) (period : Fin n → ℝ) (a t : ℝ)
    {U V W : Space n → E} (hu : ContDiff ℝ ∞ U) (hv : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ W) :
    Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n) U V t ≤
      2 * Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n) U W t +
      2 * Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n) V W t := by
  have pair {F : Type} [NormedAddCommGroup F] (x y z : F) :
      ‖x-y‖^2 ≤ 2 * ‖x-z‖^2 + 2 * ‖y-z‖^2 := by
    have tri := dist_triangle x z y
    rw [dist_comm z y] at tri
    simp only [dist_eq_norm] at tri
    have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
    nlinarith only [sq,sq_nonneg (‖x-z‖ - ‖y-z‖)]
  rw [Reg.mass_eq_jet_sum _ _ _ _ _ _ _ _ _ _ hu hv,
    Reg.mass_eq_jet_sum _ _ _ _ _ _ _ _ _ _ hu hw,
    Reg.mass_eq_jet_sum _ _ _ _ _ _ _ _ _ _ hv hw,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => pair _ _ _

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 3600000 in
theorem strong_top (hr : 0 < R) (hp : ∀ i, 0 < period i)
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
    ∃ G : ℝ, 0 < G ∧ ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t ∈ Icc 0 b,
      Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V j) t ≤ G := by
  let p := N - sob (n+1) - 1
  have hp₀ : sob (n+1) ≤ p := by omega
  have available : p+1+sob (n+1) ≤ N := by omega
  obtain ⟨dir,C,F,normal,law,s,hW⟩ := slab_system hr period hp sys compact safe
  let S : Reg.System e none dir C B F (p+1) N := {s with order := by omega}
  obtain ⟨d,hd,run⟩ := slab_cone hr period hp b hb a ha S normal
  obtain ⟨L,hL,low⟩ := slab_raise hr hp sys prof compact safe b hb M V sm per live
    hp₀ available initial d hd
  obtain ⟨i₀,tail⟩ := eventually_atTop.mp (live.and low)
  obtain ⟨i₁,small⟩ := initial d hd 1 one_pos
  let k := max i₀ i₁
  have k₀ : i₀ ≤ k := le_max_left _ _
  have k₁ : i₁ ≤ k := le_max_right _ _
  obtain ⟨P,refBound⟩ := slab_reference_bound hr hp b d hd (N+2) (sm k) (per k)
  have pos : 0 ≤ max L P := hL.trans (le_max_left _ _)
  obtain ⟨G,hG,estimate⟩ := run (max L P) pos
  have bound (i : ℕ) (hi : k ≤ i) (t : ℝ) (ht : t ∈ Icc 0 b) :
      Reg.mass e none N (lower a) (upper a period) (Axes.origin e none) (spatial n)
        (V i) (V k) t ≤ G := by
    have inside (x : Space n) (hx : time n x ∈ Icc 0 b) (hdx : |longitudinal n x| ≤ d) :
        ({S with L := max L P, nonneg := pos} :
          Reg.System e none dir C B F (p+1) N).At (V i) (V k) x := by
      obtain ⟨ui,bi⟩ := (tail i (k₀.trans hi)).2 x hx hdx
      have uk := ((tail k k₀).2 x hx hdx).1
      refine ⟨sm i,sm k,hW.symm ▸ ui,hW.symm ▸ uk,
        slab_solves law ((tail i (k₀.trans hi)).1 x hx).1,
        slab_solves law ((tail k k₀).1 x hx).1,?_,?_⟩
      · exact fun α hα hn => (bi α hα hn).trans (le_max_left _ _)
      · exact fun α hα _ => (refBound x hx hdx α hα).trans (le_max_right _ _)
    have mass := (estimate _ _ (per i) (per k) inside t ht).trans
      (mul_le_mul_of_nonneg_left (small i (k₁.trans hi) k k₁) hG.le)
    rwa [mul_one] at mass
  refine ⟨2*G+2*G,by positivity,k,?_⟩
  intro i hi j hj t ht
  exact (slab_mass_pair N period a t (sm i) (sm j) (sm k)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (bound i hi t ht) (by norm_num))
      (mul_le_mul_of_nonneg_left (bound j hj t ht) (by norm_num)))

end Cusp.Cartesian
