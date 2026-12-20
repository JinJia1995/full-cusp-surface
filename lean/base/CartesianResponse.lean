import CartesianCusp
import CartesianBounded
import CartesianFamily

/-!
# The lifespan along a smooth family of initial data

Fix the support interval and the family before choosing the parameter
radius. The initial cell and the finite set of spatial derivatives come
from the cusp theorem. Joint smoothness bounds the variation of these
derivatives on that cell by a constant times the absolute value of the
parameter. This gives the same order of error for the lifespan, with
uniform constants in the cusp bounds.
-/
namespace Cusp.Cartesian
open Filter Frame Set Strip SimpleWave StripNorm
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : Normal.Symbols (Fin n) E}
  {S : Q (Fin n) E → LocalEnergy.Form E} {A : E → E →L[ℝ] E}
  {K W : Set (Q (Fin n) E)} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω : Set E}

set_option maxHeartbeats 3000000 in
theorem Problem.response (p : Problem b S A K W f w x₀ Ω) :
    ∃ (R : ℝ) (hr : 0 < R), ∀ (period : Fin n → ℝ) (hp : ∀ i, 0 < period i),
    let ax := axes hr period hp
    let m := cylinderVolume hr period hp
    Reg.CauchyTheory ax b A Ω m (f ∘ longitudinal n) →
    ∀ P D₀ : ℝ, ∀ F : ℝ → Point n → E, ContDiff ℝ ∞ (Function.uncurry F) →
    (∀ z, F 0 z = f (z 0)) →
    (∀ r z, D₀ ≤ |z 0-P| → F r z = f (z 0)) →
    (∀ r, ∀ i : Fin n, Function.Periodic (F r) (period i • (Pi.single i.succ 1 : Point n))) →
    ∃ t₀ r₀ C ε m₀ M₀ B Lp : ℝ,
    0 < t₀ ∧ t₀ < Plane.T w x₀ ∧ 0 < r₀ ∧ 0 < C ∧
    0 < ε ∧ 0 < m₀ ∧ 0 < M₀ ∧ 0 < B ∧ 0 < Lp ∧
    ∀ r : ℝ, |r| ≤ r₀ →
    ∃ (T : ℝ) (V : Space n → E),
      t₀ < T ∧ |T-Plane.T w x₀| ≤ C*|r| ∧
      (∀ z : Point n, V (spatial n z) = F r z) ∧
      (∀ i, Function.Periodic V (ax.period i)) ∧
      (∀ x, time n x ∈ Ico 0 T → V x ∈ Ω ∧ ContDiffAt ℝ ∞ V x ∧
        Reg.PhysicalEquation e none (some 0) (fun i : Fin n => some i.succ) b A V x) ∧
      Reg.SmoothLifespan ax b A Ω (lift (F r)) T V ∧
      SingularPath ax V t₀ T ε m₀ M₀ B Lp ∧
      ∃ z : Icc (lower R) (upper R period), ∃ q : ℝ, |q| ≤ B ∧ ∀ G : Space n → E,
        ContDiffAt ℝ 1 G (ax.labelLine T z q) →
        ¬ (∀ᶠ x in 𝓝 (ax.labelLine T z q), time n x ∈ Ioo t₀ T → G x = V x) := by
  obtain ⟨ref, _, run⟩ := p.smooth
  refine ⟨ref.r, ref.width, ?_⟩
  intro period hp ax m lc P D₀ F smooth zero tail per
  obtain ⟨σ, hσ, size, short⟩ := run period hp lc
  obtain ⟨N, choose⟩ := short σ hσ le_rfl
  obtain ⟨a, b', _, _, _, _, δ, ξ₀, ε, m₀, M₀, B, Lp, _, _, hδ, hξ, hε, hm, hM, hB, hL, solve⟩ :=
    choose N le_rfl P D₀
  let g := fun r => lift (F r)
  have joint : ContDiff ℝ ∞ (Function.uncurry g) :=
    smooth.comp (contDiff_fst.prodMk ((spaceProj n).contDiff.comp contDiff_snd))
  have base : g 0 = f ∘ longitudinal n := funext fun x => zero (spaceProj n x)
  obtain ⟨L, r₁, hL₁, hr₁, estimate⟩ := family_mass N a b' g (fun _ => joint.contDiffAt)
  rw [base] at estimate
  let c := L/δ
  have cp : 0 < c := div_pos hL₁ hδ
  refine ⟨Plane.T w x₀-σ, min r₁ (ξ₀/c), c/100, ε, m₀, M₀, B, Lp,
    sub_pos.mpr (size.trans_lt ref.time), sub_lt_self _ hσ, lt_min hr₁ (div_pos hξ cp),
    by positivity, hε, hm, hM, hB, hL, ?_⟩
  intro r small
  obtain ⟨s₁, s₀⟩ := le_min_iff.mp small
  have range : c*|r| ≤ ξ₀ := (le_div_iff₀' cp).mp s₀
  have bound : Reg.mass e none N a b' (Axes.origin e none) (spatial n) (g r)
      (f ∘ longitudinal n) 0 ≤ (c*|r| * δ)^2 := by
    rw [mul_right_comm c, show c*δ = L from div_mul_cancel₀ L hδ.ne']
    exact estimate r s₁
  have reg : ContDiff ℝ ∞ (g r) :=
    joint.comp ((contDiff_const (c := r)).prodMk contDiff_id)
  have exterior (x : Space n) (_ : time n x = 0) (far : D₀ ≤ |longitudinal n x-P|) :
      g r x = (f ∘ longitudinal n) x := tail r (spaceProj n x) far
  obtain ⟨T, V, life, _, err, trace, periodic, sol, maximal, path, endpoint, _⟩ :=
    solve (c*|r|) (mul_nonneg cp.le (abs_nonneg r)) range (g r) reg exterior
      (lift_transverse ref.width hp (per r)) bound
  have late := (lt_add_of_pos_right (Plane.T w x₀-σ) (half_pos hσ)).trans_le life.1
  exact ⟨T, V, late, err.trans_eq (by ring), fun z => trace _ (spatial_none z),
    periodic, sol, maximal, path, endpoint⟩

end Cusp.Cartesian
