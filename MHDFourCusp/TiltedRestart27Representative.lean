import MHDFourCusp.TiltedRestart27Mollifier
import FriedrichsJetUniformSup
import FriedrichsSpatialJetLimit
import FriedrichsSmoothBootstrap

/-!
# The classical representative of the compatible Sobolev perturbation

Two extra L² words suffice for uniform convergence of each spatial
word. The differential is identified on the entire physical cover.
All orders use the same representative and the same sequence.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open LocalConstruction (cover3 cylinderSection cover3_cylinderSection coveredKernel
  compactKernel_ae repoKernel_tsupport_cell cylinderJet_uniform_sup_limit
  coveredKernel_pullback cylinderAxisCLM cylinderAxisCLM_eq cylinderAxisCLM_bound
  contDiffOn_cylinderAxisCLM)
open Cartesian (kernel smoothingBump mollify_ae)
open scoped ContDiff

variable {N r : ℕ} {J : Jets} {α : List (Fin 3)}

def representative (v : Mode) (z : Space) : State :=
  limUnder atTop fun i => regularize i v z

theorem representative_ae (v : Mode) : representative v =ᵐ[volume] lift v := by
  filter_upwards [mollify_ae margin (lift_locally v)] with z hz
  exact hz.limUnder_eq

theorem representative_periods (v : Mode) : GraphStep.Periods (representative v) := by
  intro j z
  simp only [representative,regular_periods _ v j z]

def nativeSmooth (i : ℕ) (v : Mode) : TorusCylinder → State :=
  coveredKernel (kernel margin i) v

theorem native_lift (i : ℕ) (v : Mode) :
    nativeSmooth i v ∘ quotient = regularize i v :=
  funext (fun z => coveredKernel_pullback _ _ z)

theorem Weak.native (h : Weak N J) (i : ℕ) (hα : α.length ≤ N) :
    ⇑(regularClass i (J α)) =ᵐ[volume]
      LocalConstruction.cylinderJet spatialAxis α (nativeSmooth i (J [])) := by
  let φ := smoothingBump 2 margin i
  have eq : ⇑(regularClass i (J α)) =ᵐ[volume] nativeSmooth i (J α) :=
    compactKernel_ae (kernel (n := 2) margin i) φ.continuous_normed φ.hasCompactSupport_normed
      (repoKernel_tsupport_cell margin i (le_refl (length/2)) (le_refl (length/2))) _
  refine eq.trans (EventuallyEq.of_eq ?_)
  funext z
  change nativeSmooth i (J α) z =
    cylinderJet α (nativeSmooth i (J []) ∘ quotient) (cylinderSection z)
  rw [native_lift,h.mixed i hα,← native_lift,Function.comp_apply,quotient,cover3_cylinderSection]

theorem Weak.uniform (h : Weak N J) (hα : α.length+2 ≤ N) :
    TendstoUniformly (fun i => regularize i (J α)) (representative (J α)) atTop := by
  have hu (i : ℕ) (_ : Unit) (_ : () ∈ (univ : Set Unit)) :
      ContDiff ℝ ∞ (nativeSmooth i (J []) ∘ quotient) := by
    rw [native_lift]
    exact regular_smooth i _
  obtain ⟨g,limit⟩ := cylinderJet_uniform_sup_limit (p := length) (q := length)
    (univ : Set Unit) α (fun i _ => nativeSmooth i (J []))
    (fun i _ β => regularClass i (J β))
    (fun i t _ => hu i t (mem_univ _))
    (fun i _ _ β hβ => h.native i (by rw [List.length_append]; omega))
    (fun β _ => ⟨fun _ => J (α++β),by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [Metric.tendsto_nhds.mp (strong_class (J (α++β))) δ hδ] with i hi _ _
      rw [dist_comm]
      exact hi⟩)
  have up : TendstoUniformly (fun i => regularize i (J α)) (fun z => g ((),quotient z))
      atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp limit δ hδ] with i hi z
    have val := hi ((),quotient z) ⟨mem_univ _,mem_univ _⟩
    have eq : LocalConstruction.cylinderJet spatialAxis α (nativeSmooth i (J []))
        (quotient z) = regularize i (J α) z := by
      rw [quotient,LocalConstruction.cylinderJet_cover3]
      change cylinderJet α (nativeSmooth i (J []) ∘ quotient) z = _
      rw [native_lift,h.mixed i (by omega)]
    rw [← eq]
    exact val
  rw [show representative (J α) = (fun z => g ((),quotient z)) from
    funext fun z => (up.tendsto_at z).limUnder_eq]
  exact up

theorem Weak.continuous (h : Weak N J) (hα : α.length+2 ≤ N) :
    Continuous (representative (J α)) :=
  (h.uniform hα).continuous (Eventually.of_forall fun i => (regular_smooth i _).continuous)

theorem Weak.hasDeriv (h : Weak N J) (hα : α.length+3 ≤ N) (z : Space) :
    HasFDerivAt (representative (J α))
      (cylinderAxisCLM (fun j => representative (J (α++[j])) z)) z := by
  let D := fun i (x : Space) => cylinderAxisCLM (fun j => regularize i (J (α++[j])) x)
  let Q := fun (x : Space) => cylinderAxisCLM (fun j => representative (J (α++[j])) x)
  have hd (i : ℕ) (x : Space) (_ : x ∈ (univ : Set Space)) :
      HasFDerivAt (regularize i (J α)) (D i x) x := by
    have step (j : Fin 3) : fderiv ℝ (regularize i (J α)) x (spatialAxis j) =
        regularize i (J (α++[j])) x :=
      (h α (by omega) j).convolve (lift_locally _) (lift_locally _) (kernel margin i)
        (smoothingBump 2 margin i).contDiff_normed
        (smoothingBump 2 margin i).hasCompactSupport_normed x
    have eq : D i x = fderiv ℝ (regularize i (J α)) x := by
      unfold D
      simp_rw [← step]
      exact cylinderAxisCLM_eq _
    rw [eq]
    exact ((regular_smooth i _).differentiable (by simp) x).hasFDerivAt
  have du : TendstoUniformlyOn D Q atTop (univ : Set Space) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hs : 0 < δ/4 := by positivity
    have all : ∀ᶠ i : ℕ in atTop, ∀ j : Fin 3, ∀ x : Space,
        dist (representative (J (α++[j])) x) (regularize i (J (α++[j])) x) < δ/4 :=
      eventually_all.mpr fun j => Metric.tendstoUniformly_iff.mp
        (h.uniform (α := α++[j]) (by simp; omega)) _ hs
    filter_upwards [all] with i hi x _
    rw [dist_eq_norm]
    refine (cylinderAxisCLM_bound _ _ _ hs.le (fun j => ?_)).trans_lt (by linarith only [hδ])
    simpa only [dist_eq_norm] using (hi j x).le
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ du.tendstoLocallyUniformlyOn
    hd (fun x _ => (h.uniform (α := α) (by omega)).tendsto_at x) (mem_univ z)

theorem Weak.regularity (h : Weak N J) (hα : α.length + r + 2 ≤ N) :
    ContDiff ℝ r (representative (J α)) := by
  induction r generalizing α with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact h.continuous (by omega)
  | succ r ih =>
    have hd := h.hasDeriv (α := α) (by omega)
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hd z).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (representative (J α)) =
        (fun x => cylinderAxisCLM fun j => representative (J (α++[j])) x) from
      funext fun x => (hd x).fderiv,← contDiffOn_univ]
    exact contDiffOn_cylinderAxisCLM univ (fun j => representative (J (α++[j])))
      (fun j => (ih (α := α++[j]) (by simp; omega)).contDiffOn)

theorem Weak.word (h : Weak N J) (hα : α.length+2 ≤ N) :
    cylinderJet α (representative (J [])) = representative (J α) := by
  induction α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α j ih =>
    have hl : α.length+3 ≤ N := by simp at hα; omega
    rw [cylinderJet,Embedding.mixed_append,show Chain.mixed spatialAxis α
      (representative (J [])) = _ from ih (by omega)]
    funext z
    change fderiv ℝ (representative (J α)) z (spatialAxis j) = _
    rw [(h.hasDeriv hl z).fderiv]
    simp [spatialAxis,LocalConstruction.cylinderAxisCLM_apply,Pi.single_apply,ite_smul]

theorem Weak.canonical (h : Weak N J) (hr : r+2 ≤ N) (hN : 3 ≤ N)
    (zero : Solenoidal J) :
    let f := representative (J [])
    ContDiff ℝ r f ∧ GraphStep.Periods f ∧ (∀ z, Divergence.datumDiv f z = 0) ∧
      f =ᵐ[volume] lift (J []) ∧
      (∀ g, Continuous g → g =ᵐ[volume] lift (J []) → g = f) ∧
      ∀ α : List (Fin 3), α.length ≤ r →
        cylinderJet α f =ᵐ[volume] lift (J α) ∧
        TendstoUniformly (fun i => cylinderJet α (regularize i (J []))) (cylinderJet α f) atTop := by
  intro f
  have cf : Continuous f := h.continuous (α := []) (by simp; omega)
  refine ⟨h.regularity (α := []) (by simpa using hr),representative_periods _,?_,
    representative_ae _,fun g cg hg => Measure.eq_of_ae_eq (hg.trans (representative_ae _).symm) cg cf,?_⟩
  · have eq : Divergence.datumDiv f =
        fun z => ∑ j : Fin 3, representative (J [j]) z (mag j) := by
      funext z
      refine Finset.sum_congr rfl ?_
      intro j _
      change cylinderJet [j] (representative (J [])) z (mag j) = _
      rw [h.word (show [j].length+2 ≤ N from hN)]
    have cont : Continuous (Divergence.datumDiv f) := by
      rw [eq]
      exact continuous_finset_sum _ fun j _ => (coord (mag j)).continuous.comp
        (h.continuous (α := [j]) hN)
    have ae : Divergence.datumDiv f =ᵐ[volume] 0 := by
      filter_upwards [zero,eventually_all.mpr (fun j : Fin 3 => representative_ae (J [j]))]
        with z hz he
      rw [eq]
      exact (Finset.sum_congr rfl (fun j _ => congrArg (fun u : State => u (mag j)) (he j))).trans hz
    exact congrFun (Measure.eq_of_ae_eq ae cont continuous_const)
  · intro α hα
    have room : α.length+2 ≤ N := by omega
    change cylinderJet α (representative (J [])) =ᵐ[volume] _ ∧ _
    unfold f
    rw [h.word room]
    refine ⟨representative_ae _,?_⟩
    simp only [h.mixed _ (hα.trans (by omega : r ≤ N))]
    exact h.uniform room

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.Weak.canonical
