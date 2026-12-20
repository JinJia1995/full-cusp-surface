import SlabUniform
import SlabCone
import SlabSystem
import SlabCauchy
import SlabJets

/-!
# Comparison below the uniform energy order

Write s = ⌊d/2⌋+1. The difference estimate through order s+1 uses
s+2 derivatives of the reference solution in the supremum norm.
The slice bound controls 2s+2 spatial derivatives in L². The same
bound therefore suffices on both sides of the comparison.

We first fix the speed on H. Only then do we need derivative bounds
on the enlarged cell. The constants may depend on the time interval.
-/
namespace Cusp.Cartesian
open Set Filter SimpleWave StripNorm Chain Weights
open scoped ContDiff Topology

variable {n : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 2800000 in
theorem slab_comparison (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (sys : Branch.Symmetric A D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    (compact : IsCompact H) (safe : H ⊆ Ω) (b : ℝ) (hb : 0 ≤ b) (M : ℝ)
    (W : ℕ → Space n → E) (sm : ∀ i, ContDiff ℝ ∞ (W i))
    (per : ∀ i j, Function.Periodic (W i) ((axes hr period hp).period j))
    (init : SliceCauchy (axes hr period hp) (cylinderVolume hr period hp) W 0)
    (live : ∀ᶠ i in atTop, ∀ x, time n x ∈ Icc 0 b →
      (∀ᶠ y in 𝓝 x, equation A D (W i) y) ∧
      SliceBound (axes hr period hp) (cylinderVolume hr period hp)
        (f ∘ longitudinal n) H (W i) (time n x) M)
    (a : ℝ) (ha : 0 < a) :
    let S := {x | time n x ∈ Icc 0 b ∧ |longitudinal n x| ≤ a}
    UniformCauchySeqOn W atTop S ∧ UniformCauchySeqOn (fun i => fderiv ℝ (W i)) atTop S := by
  intro S
  obtain ⟨dir,C,F,normal,law,s,hW⟩ := slab_system hr period hp sys compact safe
  obtain ⟨d,hd,run⟩ := slab_cone hr period hp b hb a ha s normal
  obtain ⟨L,hL,bound⟩ := slab_uniform hr hp prof (max a d) (ha.trans_le (le_max_left _ _)) M
  obtain ⟨G,hG,estimate⟩ := run L hL
  obtain ⟨k,good⟩ := eventually_atTop.mp live
  have control (i : ℕ) (hi : k ≤ i) (x : Space n) (ht : time n x ∈ Icc 0 b)
      (hx : |longitudinal n x| ≤ max a d) :=
    bound (W i) (sm i) (per i) H x hx (good i hi x ht).2
  have compare (i : ℕ) (hi : k ≤ i) (j : ℕ) (hj : k ≤ j) :
      ∀ t ∈ Icc 0 b, Reg.mass e none (sob (n+1)) (lower a) (upper a period)
        (Axes.origin e none) (spatial n) (W i) (W j) t ≤
        G * Reg.mass e none (sob (n+1)) (lower d) (upper d period)
          (Axes.origin e none) (spatial n) (W i) (W j) 0 := by
    apply estimate (W i) (W j) (per i) (per j)
    intro x ht hx
    obtain ⟨ui,bi⟩ := control i hi x ht (hx.trans (le_max_right _ _))
    obtain ⟨uj,bj⟩ := control j hj x ht (hx.trans (le_max_right _ _))
    exact ⟨sm i,sm j,hW.symm ▸ ui,hW.symm ▸ uj,slab_solves law (good i hi x ht).1,
      slab_solves law (good j hj x ht).1,fun α hα => bi α (by omega),bj⟩
  have all := slab_cauchy hr hp a ha b d G hG sm per init ⟨k,compare⟩
  have zero : UniformCauchySeqOn W atTop S := all [] (by simp) (by simp)
  refine ⟨zero,slab_jets sys compact safe W S ?_ zero ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop k] with i hi
    intro x hx
    exact ⟨(control i hi x hx.1 (hx.2.trans (le_max_left _ _))).1,
      (sm i).differentiable (by simp) x,(good i hi x hx.1).1.self_of_nhds⟩
  · intro j
    exact all [some j] (by simp) (by simp)
  · refine ⟨L,?_⟩
    filter_upwards [eventually_ge_atTop k] with i hi
    intro x hx j
    exact (control i hi x hx.1 (hx.2.trans (le_max_left _ _))).2 [some j]
      (by simp) (by simp)

end Cusp.Cartesian
