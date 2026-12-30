import MHDFourCusp.SmallJetPull
import MHDFourCusp.SmallCoefficient
import MHDFourCusp.EntranceCellUniform

/-!
# A single small jet bound on the four incoming cells

The constants are chosen before the amplitude, the time prefix and
the perturbed development. In particular, the estimates apply to the
four charts of the same development simultaneously.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureEnergy (Box)
open MHD.PressureWord (Q state normalIndex)
open MHD.PressureWord.SmallCoefficient (Low)
open ClockVariation

variable {ε D r R ρ L F ζ δ κ E D₁ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M K : ℝ} {B : Box}

namespace Sample
variable (c : Sample i ρ L E)

local notation "Σ₀" => Sample i ρ L E
local notation "𝓕" => incoming i ρ L E

def labelTest (j : PressureWord.Index) :=
  let a := (PressureWord.gradient (state c.f) c.target j).2.1.1
  if j = normalIndex then a else c.ε⁻¹ * a

theorem uniform_labelTest :
    Uniform 𝓕 (labelTest (i := i) (ρ := ρ) (L := L) (E := E)) := by
  apply Uniform.pi
  intro j
  by_cases hj : j = normalIndex
  · simp only [labelTest,hj,if_true]
    exact (Uniform.const 𝓕 labelRow).apply (gradient_bound normalIndex)
  simp only [labelTest,if_neg hj]
  exact small_label j hj

def jetTest := (c.centered c.target,
  fun j => (smallRows c.ε (PressureWord.gradient (state c.f) c.target j),c.labelTest j))

theorem uniform_jetTest :
    Uniform 𝓕 (jetTest (i := i) (ρ := ρ) (L := L) (E := E)) :=
  (along_centered normalIndex).val.prod (Uniform.pi (fun j =>
    (small_gradients j).prod ((uniform_labelTest (i := i) (ρ := ρ) (L := L) (E := E)).smaller (g := fun c => c.labelTest j)
      (Eventually.of_forall fun c => norm_le_pi_norm c.labelTest j))))

private theorem unscale_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : F} {s : ℝ} (hs : 0 < s) (h : ‖s⁻¹ • v‖ ≤ D₁) : ‖v‖ ≤ D₁*s := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),inv_mul_le_iff₀ hs,
    mul_comm] at h
  exact h

theorem low_of_test (h : ‖c.jetTest‖ ≤ D₁) : Low c.f c.target c.ε D₁ := by
  have hv : ‖c.centered c.target‖ ≤ D₁ := (norm_fst_le c.jetTest).trans h
  have hg (j : PressureWord.Index) :
      ‖smallRows c.ε (PressureWord.gradient (state c.f) c.target j)‖ ≤ D₁ ∧
      ‖c.labelTest j‖ ≤ D₁ := by
    have hj := (norm_le_pi_norm c.jetTest.2 j).trans ((norm_snd_le c.jetTest).trans h)
    exact max_le_iff.mp hj
  have ht (j : PressureWord.Index) := max_le_iff.mp
    (show max ‖(smallRows c.ε (PressureWord.gradient (state c.f) c.target j)).1‖
      ‖(smallRows c.ε (PressureWord.gradient (state c.f) c.target j)).2‖ ≤ D₁ from (hg j).1)
  refine ⟨?_,fun j => ?_,fun j => ?_,fun j => ?_,?_,fun j hj => ?_⟩
  · apply unscale_norm (pow_pos c.pos 2)
    have he := (norm_snd_le _).trans hv
    simpa only [centered,Prod.snd_sub,smallRows_eval,sub_zero] using he
  · exact unscale_norm c.pos ((norm_fst_le _).trans (ht j).1)
  · exact unscale_norm c.pos ((norm_snd_le _).trans (ht j).1)
  · exact unscale_norm (pow_pos c.pos 2) (ht j).2
  · simpa only [labelTest,if_true,Real.norm_eq_abs] using (hg normalIndex).2
  · rw [← Real.norm_eq_abs]
    apply unscale_norm c.pos
    simpa only [labelTest,if_neg hj,smul_eq_mul] using (hg j).2

end Sample

structure SmallJets (i : Family) (ρ L E ε D₁ : ℝ) : Prop where
  large : 1 ≤ D₁
  tests : ∀ c : Sample i ρ L E, c.ε = ε → Low c.f c.target ε D₁

theorem small_jets (i : Family) (ρ L E : ℝ) :
    ∃ D₁ : ℝ, 1 ≤ D₁ ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), SmallJets i ρ L E ε D₁ := by
  obtain ⟨A,_,s,hs,hh⟩ := Sample.uniform_jetTest (i := i) (ρ := ρ) (L := L) (E := E)
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  filter_upwards [hs] with ε hε
  refine ⟨le_max_left _ _,fun c hc => ?_⟩
  rw [← hc]
  exact c.low_of_test ((hh (show c.ε ∈ s by rw [hc]; exact hε)).trans (le_max_right _ _))

theorem four_small_jets (ρ L E : ℝ) :
    ∃ D₁ : ℝ, 1 ≤ D₁ ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, SmallJets i ρ L E ε D₁ := by
  classical
  choose A _ h using fun i => Sample.uniform_jetTest (i := i) (ρ := ρ) (L := L) (E := E)
  obtain ⟨D₁,hD⟩ := (Finset.univ.image A).exists_le
  refine ⟨max 1 D₁,le_max_left _ _,eventually_all.mpr fun i => ?_⟩
  obtain ⟨s,hs,hh⟩ := h i
  filter_upwards [hs] with ε hε
  refine ⟨le_max_left _ _,fun c hc => ?_⟩
  rw [← hc]
  exact c.low_of_test ((hh (show c.ε ∈ s by rw [hc]; exact hε)).trans
    ((hD _ (Finset.mem_image_of_mem A (Finset.mem_univ i))).trans (le_max_right _ _)))

theorem SmallJets.on_cell (hs : SmallJets i ρ L E ε D₁)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hq : 260 ≤ q) (hE : ∃ Z, Regional.Control ε Z E)
    (hflat : L*ε < (fixedSelection i).r)
    (hw : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (c : Cell q ρ L κ M K B u w) :
    B.On (fun z => Low (chart u w ρ) z ε D₁) := by
  intro s ht z hz
  have hp := c.points s ht z hz
  have ht' : s ∈ interior (Times ε τ i) := by
    rw [Times,interior_Icc]
    exact ⟨by linarith only [hf.start,ht.1,h.time.short],ht.2.trans_lt hf.stop⟩
  rw [ClockVariation.space_event] at hp ⊢
  exact hs.tests ⟨ε,D,r,R,F,ζ,N,q,p₀,P,C,τ,a,x,T,U,d,ξ,u,w,t,s,_,_,h,g,hg,hq,hE,ht',
    inner_label g.size.1 (abs_le.mp ((hf.labels hz).trans hw)),hp.smooth,hp.gap,hflat⟩ rfl

end MHDFourCusp.Terminal.EntranceCell
end
