import MHDFourCusp.ParameterFlow
import MHDFourCusp.EarlyInteraction

/-!
# The scaled slab from a smooth family of physical solutions

We construct the normalized perturbation by integrating the ε derivative
over a segment, including ε = 0. We then construct the characteristic of
each physical field. Neither a family of flows nor differentiability of
the quotient at zero is an input.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.Linearized.Scaled
open Filter Topology Set MeasureTheory PlaneFlow.Parameter
open PlaneEquations (Point Field Scalar SolutionAt CharacteristicAt)
open scoped ContDiff
noncomputable section

/-- The label is the physical position on the initial slice. -/
def raySpeed (U : ℝ → Field) (i : Family) (p : Triple) :=
  eigenvalue i (U p.1 p.2)

def rayChart (U : ℝ → Field) (i : Family) (ε : ℝ) : Scalar :=
  PlaneFlow.position (eigenvalue i ∘ U ε)

def SafeSpeed (U : ℝ → Field) (i : Family) (T ε : ℝ) : Prop :=
  ∀ z : Point, z.1 ∈ Ico 0 T → U ε z ∈ oblique ∧ |eigenvalue i (U ε z)| < 2

variable {U : ℝ → Field} {i : Family} {T ε : ℝ} {q : Point}

theorem SafeSpeed.safe (h : SafeSpeed U i T ε)
    (hf : ContDiff ℝ ∞ (Function.uncurry U)) (hq : q.1 ∈ Ico 0 T) :
    (ε,q) ∈ jointSafe (raySpeed U i) := by
  have hd := h q hq
  refine mem_jointSafe ?_ hd.2
  have hu := (hf.continuous.tendsto (ε,q)).eventually (oblique_open.mem_nhds hd.1)
  filter_upwards [hu] with p hp
  exact (eigenvalue_smooth i hp).comp p hf.contDiffAt

theorem SafeSpeed.box_subset (h : SafeSpeed U i T ε)
    (hf : ContDiff ℝ ∞ (Function.uncurry U)) (hq : q.1 ∈ Ico 0 T) :
    box ε q.1 q.2 ⊆ jointSafe (raySpeed U i) := by
  rintro ⟨e,t,x⟩ ⟨he,ht,_⟩
  change e = ε at he
  subst e
  exact h.safe hf (q := (t,x)) ⟨ht.1,ht.2.trans_lt hq.2⟩

/-- Joint smoothness includes the ambient derivative at t = 0. -/
theorem SafeSpeed.chart (h : SafeSpeed U i T ε) (hf : ContDiff ℝ ∞ (Function.uncurry U))
    (hq : q.1 ∈ Ico 0 T) :
    ContDiffAt ℝ ∞ (Function.uncurry (rayChart U i)) (ε,q) :=
  PlaneFlow.Parameter.smooth hq.1 (h.box_subset hf hq)

theorem SafeSpeed.characteristic (h : SafeSpeed U i T ε)
    (hf : ContDiff ℝ ∞ (Function.uncurry U)) (hq : q.1 ∈ Ico 0 T) :
    CharacteristicAt i (U ε) (rayChart U i ε) q := by
  have ht := PlaneFlow.Parameter.travel hq.1 (h.box_subset hf hq)
  exact ⟨ht.smooth.of_le (by decide),ht.near.mono fun _ hz => hz.speed⟩

theorem SafeSpeed.origin (h : SafeSpeed U i T ε) (hf : ContDiff ℝ ∞ (Function.uncurry U))
    (hT : 0 < T) (a : ℝ) : rayChart U i ε (0,a) = a :=
  PlaneFlow.Parameter.origin (h.safe hf (q := (0,a)) ⟨le_rfl,hT⟩)

/-- The integral of the amplitude derivative. The definition never divides
by the amplitude. -/
def quotient (U : ℝ → Field) (ε : ℝ) (q : Point) : State :=
  ∫ s in (0:ℝ)..1, fderiv ℝ (Function.uncurry U) (s*ε,q) E

theorem quotient_smooth (hf : ContDiff ℝ ∞ (Function.uncurry U)) :
    ContDiff ℝ ∞ (Function.uncurry (quotient U)) := by
  apply contDiff_infty.mpr
  intro n
  have hd := contDiff_infty.mp (hf.fderiv_right (m := ∞) (by simp)) n
  let f := fun p : Triple × ℝ => (p.2*p.1.1,p.1.2)
  have hg : ContDiff ℝ n f := (contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd
  exact PlaneFlow.smooth_average ((hd.comp hg).clm_apply contDiff_const)

theorem quotient_identity (hf : ContDiff ℝ ∞ (Function.uncurry U)) (ε : ℝ) (q : Point) :
    ε • quotient U ε q = U ε q - U 0 q := by
  let f := fun s : ℝ => (s*ε,q)
  have hd (s : ℝ) : HasDerivAt f (ε,0) s := by
    simpa only [one_mul] using (((hasDerivAt_id' s).mul_const ε).prodMk (hasDerivAt_const s q))
  have hu (s : ℝ) : HasDerivAt (Function.uncurry U ∘ f)
      (ε • fderiv ℝ (Function.uncurry U) (f s) E) s := by
    have he := ((hf.differentiable (by simp)) (f s)).hasFDerivAt.comp_hasDerivAt s (hd s)
    rw [show ((ε,0) : Triple) = ε • E by ext <;> simp [E],map_smul] at he
    exact he
  have hc := (hf.continuous_fderiv (by simp)).comp
    (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt)
  have hi : Continuous (fun s => ε • fderiv ℝ (Function.uncurry U) (f s) E) :=
    continuous_const.smul (hc.clm_apply continuous_const)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hu s)
    (hi.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at he
  simpa [f,quotient] using he

theorem quotient_zero (hf : ContDiff ℝ ∞ (Function.uncurry U)) (q : Point) :
    quotient U 0 q = deriv (fun e => U e q) 0 := by
  have hd : HasDerivAt (fun e => U e q) (fderiv ℝ (Function.uncurry U) (0,q) E) 0 :=
    ((hf.differentiable (by simp)) (0,q)).hasFDerivAt.comp_hasDerivAt (f := fun e : ℝ => (e,q)) 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ q))
  simp [hd.deriv,quotient]

theorem quotient_physical (hf : ContDiff ℝ ∞ (Function.uncurry U)) (h₀ : U 0 q = rest)
    (ε : ℝ) : physical ε (quotient U ε q) = U ε q := by
  rw [physical,quotient_identity hf,h₀,add_sub_cancel]

/-- Only the actual slab is needed for the physical equations and the
constant solution. The global smooth extension away from it may be chosen
freely. -/
theorem Slab.of_family (hT : 0 < T) (hf : ContDiff ℝ ∞ (Function.uncurry U))
    (h₀ : ∀ z : Point, z.1 ∈ Ico 0 T → U 0 z = rest)
    (hi : ∀ᶠ e : ℝ in 𝓝 0, ∀ x, U e (0,x) = data e x)
    (hs : ∀ᶠ e : ℝ in 𝓝 0, SafeSpeed U i T e)
    (hp : ∀ᶠ e : ℝ in 𝓝 0, ∀ z : Point, z.1 ∈ Ioo 0 T → SolutionAt 1 (U e) z) :
    Slab (quotient U) (rayChart U i) i T := by
  apply Slab.of_physical hT
  · exact fun _ _ => (quotient_smooth hf).contDiffAt.of_le (by decide)
  · exact fun _ hq => (hs.self_of_nhds.chart hf hq).of_le (by decide)
  · filter_upwards [hi,hs] with e he hv
    intro x
    exact ⟨(quotient_physical hf (h₀ (0,x) ⟨le_rfl,hT⟩) e).trans (he x),hv.origin hf hT x⟩
  · filter_upwards [hp,hs] with e he hv
    intro z hz
    have hu := he z hz
    have hc := hv.characteristic hf (q := z) ⟨hz.1.le,hz.2⟩
    have hn : ∀ᶠ p : Point in 𝓝 z, p.1 ∈ Ioo 0 T :=
      continuousAt_fst.tendsto.eventually (Ioo_mem_nhds hz.1 hz.2)
    have hq : physical e ∘ quotient U e =ᶠ[𝓝 z] U e :=
      hn.mono fun p ht => quotient_physical hf (h₀ p ⟨ht.1.le,ht.2⟩) e
    refine ⟨⟨hu.smooth.congr_of_eventuallyEq hq,?_,?_,?_⟩,hc.smooth,?_⟩
    · rw [hq.self_of_nhds]
      exact hu.admissible
    · filter_upwards [hq,hu.plane] with p h₁ h₂
      rwa [h₁]
    · filter_upwards [hq.eventuallyEq_nhds,hu.system] with p h₁ h₂
      rwa [h₁.fderiv_eq,h₁.self_of_nhds]
    · filter_upwards [hn,hc.flow] with p ht h₁
      have h₂ := quotient_physical hf
        (h₀ (Interaction.graph (rayChart U i e) p) ⟨ht.1.le,ht.2⟩) e
      rw [Function.comp_apply,h₂]
      exact h₁

end
end MHDFourCusp.MHD.Linearized.Scaled
