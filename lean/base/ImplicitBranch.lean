import CartesianCusp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A smooth local branch of a finite-dimensional equation

Adjoin the parameter to the equation, mapping (q,y) to (q,F(q,y)).
The derivative has trivial kernel precisely when its restriction to
the unknown y has trivial kernel. In finite dimension this gives a
local inverse. Injectivity persists on a neighborhood, where we apply
the smooth inverse theorem pointwise to the same inverse map.
-/
namespace Cusp.Branch
open Filter
open scoped ContDiff Topology
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem derivative_equiv (D : X →L[ℝ] X) (inj : Function.Injective D) :
    ∃ J : X ≃L[ℝ] X, (J : X →L[ℝ] X) = D := by
  have surj := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp inj
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv,rfl⟩

theorem smooth_local_inverse (H : X → X) (x : X)
    (smooth : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ H u)
    (inj : Function.Injective (fderiv ℝ H x)) :
    ∃ G : X → X, G (H x) = x ∧
      (∀ᶠ y in 𝓝 (H x), ContDiffAt ℝ ∞ G y ∧ H (G y) = y ∧
        Function.Injective (fderiv ℝ H (G y))) ∧
      ∀ᶠ u in 𝓝 x, G (H u) = u := by
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  have hx := smooth.self_of_nhds
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  obtain ⟨J,hJ⟩ := derivative_equiv _ inj
  have dH : HasFDerivAt H (J : X →L[ℝ] X) x := by
    rw [hJ]
    exact (hx.differentiableAt hn).hasFDerivAt
  let h := hx.toPartialHomeomorph H dH hn
  have src : x ∈ h.source := hx.mem_toPartialHomeomorph_source dH hn
  have tgt : H x ∈ h.target := h.map_source src
  have back : h.symm (H x) = x := h.left_inv src
  have near : Tendsto h.symm (𝓝 (H x)) (𝓝 x) := by
    simpa only [back] using (h.continuousAt_symm tgt).tendsto
  have dh := (hx.fderiv_right (m := 0) (by simp)).continuousAt
  have stable : ∀ᶠ u in 𝓝 x, Function.Injective (fderiv ℝ H u) :=
    dh.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds inj)
  refine ⟨h.symm,back,?_,?_⟩
  · filter_upwards [h.open_target.mem_nhds tgt,near.eventually smooth,near.eventually stable]
      with y hy reg hyinj
    obtain ⟨K,hK⟩ := derivative_equiv _ hyinj
    have d : HasFDerivAt H (K : X →L[ℝ] X) (h.symm y) := by
      rw [hK]
      exact (reg.differentiableAt hn).hasFDerivAt
    exact ⟨h.contDiffAt_symm (f₀' := K) hy d reg,h.right_inv hy,hyinj⟩
  · filter_upwards [h.open_source.mem_nhds src] with u hu
    exact h.left_inv hu

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem local_branch (F : P × E → E) (p : P) (z : E) (zero : F (p,z) = 0)
    (smooth : ∀ᶠ x in 𝓝 (p,z), ContDiffAt ℝ ∞ F x)
    (inj : ∀ v : E, fderiv ℝ F (p,z) (0,v) = 0 → v = 0) :
    ∃ g : P → E, g p = z ∧
      (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ g q ∧ F (q,g q) = 0 ∧
        ∀ v : E, fderiv ℝ F (q,g q) (0,v) = 0 → v = 0) ∧
      ∀ᶠ x in 𝓝 (p,z), F x = 0 → x.2 = g x.1 := by
  let H := fun x : P × E => (x.1,F x)
  let π := ContinuousLinearMap.fst ℝ P E
  have reg : ∀ᶠ x in 𝓝 (p,z), ContDiffAt ℝ ∞ H x :=
    smooth.mono fun _ hx => π.contDiff.contDiffAt.prodMk hx
  have deriv (x) (hx : ContDiffAt ℝ ∞ F x) :
      fderiv ℝ H x = π.prod (fderiv ℝ F x) :=
    (π.hasFDerivAt.prodMk (hx.differentiableAt (by simp)).hasFDerivAt).fderiv
  have full : Function.Injective (fderiv ℝ H (p,z)) := by
    rw [deriv _ smooth.self_of_nhds,injective_iff_map_eq_zero]
    rintro ⟨u,v⟩ h
    have hu : u = 0 := congrArg Prod.fst h
    subst u
    exact Prod.ext rfl (inj v (congrArg Prod.snd h))
  obtain ⟨G,center,right,left⟩ := smooth_local_inverse H (p,z) reg full
  have image : H (p,z) = (p,0) := Prod.ext rfl zero
  rw [image] at center right
  let i := fun q : P => (q,(0 : E))
  let g := fun q => (G (i q)).2
  have hi : ContDiff ℝ ∞ i := contDiff_id.prodMk contDiff_const
  have near : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ G (i q) ∧ H (G (i q)) = i q ∧
      Function.Injective (fderiv ℝ H (G (i q))) :=
    (hi.continuous.tendsto p).eventually right
  have gp : g p = z := congrArg Prod.snd center
  have hg (q : P) (hq : ContDiffAt ℝ ∞ G (i q)) : ContDiffAt ℝ ∞ g q :=
    (hq.comp q hi.contDiffAt).snd
  have graph : Tendsto (fun q => (q,g q)) (𝓝 p) (𝓝 (p,z)) := by
    rw [← gp]
    exact (contDiffAt_id.prodMk (hg p near.self_of_nhds.1)).continuousAt.tendsto
  refine ⟨g,gp,?_,?_⟩
  · filter_upwards [near,graph.eventually smooth] with q hq hs
    obtain ⟨hG,eq,mono⟩ := hq
    have first : (G (i q)).1 = q := congrArg Prod.fst eq
    have pair : G (i q) = (q,g q) := Prod.ext first rfl
    rw [pair] at eq mono
    refine ⟨hg q hG,congrArg Prod.snd eq,?_⟩
    intro v hv
    rw [deriv _ hs,injective_iff_map_eq_zero] at mono
    exact congrArg Prod.snd (mono (0,v) (Prod.ext rfl hv))
  · filter_upwards [left] with x hx
    intro h
    have level : H x = i x.1 := Prod.ext rfl h
    rw [level] at hx
    exact congrArg Prod.snd hx.symm

end
end Cusp.Branch
