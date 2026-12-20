import FriedrichsTimeExtension
import FriedrichsCylinderLimitC1
import FriedrichsNativePropagation

namespace Cusp.LocalConstruction
open Set Strip Filter Cusp.Cartesian
open scoped ContDiff Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def nativeSplit (n : ℕ) : Space n →L[ℝ] (ℝ × Point n) :=
  (time n).prod (ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (some j)))

@[simp] theorem nativeSplit_apply (n : ℕ) (x : Space n) :
    nativeSplit n x = (time n x,fun j => x (some j)) := rfl

@[simp] theorem nativeSplit_time (n : ℕ) :
    nativeSplit n (e (none : Index n)) = (1,0) := by simp [time,e]; rfl

@[simp] theorem nativeSplit_space (n : ℕ) (j : Fin (n+1)) :
    nativeSplit n (e (some j)) = (0,Pi.single j 1) := by
  apply Prod.ext
  · simp [time,e]
  · funext i
    by_cases h : i = j
    · subst i; simp [e]
    · simp [e,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (mt Option.some.inj h)]

/-- Physical-coordinate adapter for a cylinder solution. The globally
smooth representative comes from retracting time, not extending the
equation outside its existence strip. -/
theorem cylinder_solution_native {p q : ℝ} (period : Fin 2 → ℝ)
    (hp : p = period 0) (hq : q = period 1)
    (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (V : ℝ × Cylinder3 p q → E) {τ : ℝ} (hτ : 0 < τ)
    (hs : ContDiffOn ℝ ∞ (fun z : ℝ × Point 2 => V (z.1,cover3 z.2)) (Ioo (-τ) τ ×ˢ univ))
    (hE : ∀ t ∈ Ioo (-τ) τ, ∀ y : Point 2,
      let g := fun (z : ℝ × Point 2) => V (z.1,cover3 z.2)
      fderiv ℝ g (t,y) (1,0) +
        ∑ j : Fin 3, (Fin.cases A D : Fin 3 → E → E →L[ℝ] E) j (g (t,y)) (fderiv ℝ g (t,y) (0,Pi.single j 1)) = 0) :
    ∃ U : Space 2 → E, ContDiff ℝ ∞ U ∧
      (∀ j : Fin 2, Function.Periodic U (period j • e (some j.succ))) ∧
      (∀ x, time 2 x ∈ Icc (-(τ/4)) (τ/4) → U x = V (time 2 x,cover3 (fun j => x (some j)))) ∧
      ∀ x, time 2 x ∈ Ioo (-(τ/4)) (τ/4) → equation A D U x := by
  let k := fun (z : ℝ × Point 2) => V (z.1,cover3 z.2)
  obtain ⟨h,hh,hm,he⟩ := smooth_time_retraction_quarter hτ
  let g : ℝ × Point 2 → ℝ × Point 2 := fun z => (h z.1,z.2)
  have hg : ContDiff ℝ ∞ g := (hh.comp contDiff_fst).prodMk contDiff_snd
  have hgg : ContDiff ℝ ∞ (k ∘ g) :=
    contDiffOn_univ.mp (hs.comp hg.contDiffOn (fun z _ => ⟨hm z.1,mem_univ _⟩))
  let U := (k ∘ g) ∘ nativeSplit 2
  have hU : ContDiff ℝ ∞ U := hgg.comp (nativeSplit 2).contDiff
  have hPer (j : Fin 2) (x : Point 2) :
      cover3 (p := p) (q := q) (x + period j • (Pi.single j.succ 1 : Point 2)) = cover3 x := by
    fin_cases j
    · subst p
      simp [cover3,Pi.single_apply,AddCircle.coe_add]
    · subst q
      simp [cover3,Pi.single_apply,AddCircle.coe_add]
  refine ⟨U,hU,?_,?_,?_⟩
  · intro j x
    change (k ∘ g) (nativeSplit 2 (x + period j • e (some j.succ))) =
      (k ∘ g) (nativeSplit 2 x)
    rw [map_add,map_smul,nativeSplit_space]
    simp only [Function.comp_apply,k,g,Prod.smul_mk,smul_zero,Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,add_zero,hPer]
  · intro x hx
    simp only [U,Function.comp_apply,nativeSplit_apply,k,g,he _ hx]
  · intro x hx
    have heq : U =ᶠ[𝓝 x] k ∘ nativeSplit 2 := by
      filter_upwards [(time 2).continuous.continuousAt.tendsto.eventually
        (show ∀ᶠ t in 𝓝 (time 2 x), t ∈ Ioo (-(τ/4)) (τ/4) from isOpen_Ioo.mem_nhds hx)] with y hy
      simp only [U,Function.comp_apply,nativeSplit_apply,k,g,he _ (Ioo_subset_Icc_self hy)]
    have ht : time 2 x ∈ Ioo (-τ) τ :=
      ⟨(show -τ < -(τ/4) by linarith).trans hx.1,hx.2.trans (by linarith)⟩
    have hd := ((hs (nativeSplit 2 x) ⟨ht,mem_univ _⟩).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩)).differentiableAt (by simp)
    have Hd := ((hd.hasFDerivAt.comp x (nativeSplit 2).hasFDerivAt).congr_of_eventuallyEq heq).fderiv
    have hval : U x = k (nativeSplit 2 x) := heq.eq_of_nhds
    unfold equation
    rw [Hd,hval]
    simp only [ContinuousLinearMap.comp_apply,nativeSplit_time,nativeSplit_space]
    have H := hE (time 2 x) ht (fun j => x (some j))
    dsimp only at H
    rw [Fin.sum_univ_succ] at H
    simpa only [Fin.cases_zero,Fin.cases_succ,add_assoc] using H

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_solution_native
