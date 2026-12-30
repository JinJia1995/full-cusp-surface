import MHDFourCusp.GeneralPlaneFormation
import MHDFourCusp.GeneralOrdering

/-!
# Plane formation, including the two ordering tests

For one profile the finitely many strict comparisons hold with one
threshold. On a compact family a common positive gap suffices. There
is no order conclusion for a tie in both coefficients.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile)
open scoped ContDiff

variable {b ε ρ : ℝ} {φ : ℝ → State} {a τ : Family → ℝ}

theorem plane_theorem (hb : b ∈ fields)
    (hm : InitialTest (background b) φ a τ) :
    let d := timingData hb hm
    ∃ c : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ ε₀ > (0:ℝ),
    ∀ ε ∈ Ioo (0:ℝ) ε₀, ∃ t y x l R G U,
      PlaneResult b φ ε ρ c d t y x l R G U ∧
      ∀ i j, (rate b φ j < rate b φ i ∨
        (rate b φ i = rate b φ j ∧ (d i).σ < (d j).σ)) → t i < t j := by
  intro d
  obtain ⟨D,_,hs⟩ := support_radius hm.profile
  have jets (n : ℕ) : Continuous (jet (φ := fun _ : Unit => φ) (fun _ => hm.profile) n) :=
    continuous_const (y := jet (φ := fun _ : Unit => φ) (fun _ => hm.profile) n ())
  obtain ⟨c,ρ₀,hρ₀,get⟩ := plane_family (b := fun _ : Unit => b) (φ := fun _ => φ)
    (a := fun _ => a) (τ := fun _ => τ) (fun _ => hb) continuous_const
    (fun _ => hm) jets (fun _ => hs)
  refine ⟨c,ρ₀,hρ₀,?_⟩
  intro ρ hρ
  obtain ⟨ε₁,hε₁,solve⟩ := get ρ hρ
  obtain ⟨ε₀,hε₀,choose⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε₁ from Ioo_mem_nhdsGT hε₁).and (order_fixed d c.C))
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he
  obtain ⟨ok,order⟩ := choose he
  obtain ⟨t,y,x,l,R,G,U,plane⟩ := solve ε ok ()
  refine ⟨t,y,x,l,R,G,U,plane,?_⟩
  intro i j less
  have lt : Earlier (d i) (d j) := by
    unfold Earlier d
    rw [timingData_k,timingData_k]
    exact less
  exact order i j lt _ _ (plane.expansion i).1 (plane.expansion j).1

theorem plane_uniform {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D : ℝ}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hs : ∀ p x, D < |x| → φ p x = 0) :
    let d := fun p => timingData (hb p) (hm p)
    ∃ c : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∀ γ > (0:ℝ), ∃ ε₀ > (0:ℝ),
    ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ p, ∃ t y x l R G U,
      PlaneResult (b p) (φ p) ε ρ c (d p) t y x l R G U ∧
      ∀ i j, EarlierBy (d p i) (d p j) γ → t i < t j := by
  intro d
  obtain ⟨c,ρ₀,hρ₀,get⟩ := plane_family hb hc hm hf hs
  have cont := timing_continuous hb hc hs hm hf
  refine ⟨c,ρ₀,hρ₀,?_⟩
  intro ρ hρ γ hg
  obtain ⟨ε₁,hε₁,solve⟩ := get ρ hρ
  have ord := order_uniform d (fun i => (cont i).1) (fun i => (cont i).2.2.1) c.C hg
  obtain ⟨ε₀,hε₀,choose⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε₁ from Ioo_mem_nhdsGT hε₁).and ord)
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he p
  obtain ⟨ok,order⟩ := choose he
  obtain ⟨t,y,x,l,R,G,U,plane⟩ := solve ε ok p
  exact ⟨t,y,x,l,R,G,U,plane,fun i j lt =>
    order i j p lt _ _ (plane.expansion i).1 (plane.expansion j).1⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.plane_theorem
#print axioms MHDFourCusp.MHD.General.plane_uniform
