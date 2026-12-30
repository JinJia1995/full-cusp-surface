import MHDFourCusp.TiltedRestart27Flux

/-!
# Sobolev regularity of the transverse repair

Only the actual words in the datum norm are used. No longitudinal
antiderivative and no derivative of the datum beyond order N occurs.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Solenoidal
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open Chain (directional mixed)
open GraphStep (Periods)
open scoped ContDiff

variable {ξ : Space → State} {N : ℕ} {α : List (Fin 3)}
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → E}

theorem linear_word (S : E →L[ℝ] F) (α : List (Fin 3)) (hf : ContDiff ℝ ∞ f) (x : Space) :
    mixed spatialAxis α (S ∘ f) x = S (mixed spatialAxis α f x) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    have h : Chain.directional spatialAxis i (S ∘ f) = S ∘ Chain.directional spatialAxis i f := by
      funext y
      exact DFunLike.congr_fun
        (S.hasFDerivAt.comp y ((contDiff_infty_iff_fderiv.mp hf).1 y).hasFDerivAt).fderiv
          (spatialAxis i)
    rw [Chain.mixed_cons,h,Chain.mixed_cons]
    exact ih ((contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const)

theorem linear_square (S : E →L[ℝ] F) (hf : ContDiff ℝ ∞ f)
    (mass : IntegrableOn (fun z => ‖mixed spatialAxis α f z‖^2) cylinder) :
    IntegrableOn (fun z => ‖mixed spatialAxis α (S ∘ f) z‖^2) cylinder := by
  have hc := (Embedding.mixed_smooth spatialAxis α (S.contDiff.comp hf)).continuous.norm.pow 2
  refine (squeeze hc.continuousOn (fun _ _ => sq_nonneg _) (mass.const_mul (‖S‖^2)) ?_).1
  intro z _
  rw [linear_word S α hf]
  exact (pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2).trans_eq (mul_pow _ _ _)

theorem sweep_square {j : Fin 2} {k : ℝ → ℝ} {A : ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (turn j))
    (mass : IntegrableOn (fun z => ‖mixed spatialAxis α f z‖^2) cylinder)
    (hk : ContDiff ℝ ∞ k) (cap : ∀ t ∈ Icc (0:ℝ) 1, |k t| ≤ A) :
    IntegrableOn (fun z => ‖mixed spatialAxis α (sweep j k f) z‖^2) cylinder := by
  rw [mixed_sweep j hk hf]
  exact (sweep_mass (Embedding.mixed_smooth spatialAxis α hf) (mixed_periodic α hp)
    mass hk cap).1

theorem pair_square {g : Space → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (mf : IntegrableOn (fun z => ‖mixed spatialAxis α f z‖^2) cylinder)
    (mg : IntegrableOn (fun z => ‖mixed spatialAxis α g z‖^2) cylinder) :
    IntegrableOn (fun z => ‖mixed spatialAxis α (f+g) z‖^2) cylinder := by
  have hc := (Embedding.mixed_smooth spatialAxis α (hf.add hg)).continuous.norm.pow 2
  refine (squeeze hc.continuousOn (fun _ _ => sq_nonneg _) ((mf.add mg).const_mul 2) ?_).1
  intro z _
  change ‖mixed spatialAxis α (f + g) z‖^2 ≤ _
  rw [Reg.mixed_add_local spatialAxis α hf.contDiffAt hg.contDiffAt]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  change _ ≤ 2 * (‖mixed spatialAxis α f z‖^2 + ‖mixed spatialAxis α g z‖^2)
  nlinarith only [sq_nonneg (‖mixed spatialAxis α f z‖-‖mixed spatialAxis α g z‖)]

private theorem component_part (smooth : ContDiff ℝ ∞ ξ)
    (mass : IntegrableOn (datumDensity N ξ) cylinder) (hα : α.length ≤ N) :
    IntegrableOn (fun z => ‖mixed spatialAxis α (component 0 ξ) z‖^2) cylinder := by
  rw [component]
  exact linear_square (α := α) (f := ξ) (coord (mag 0)) smooth (word_mass smooth mass hα).1

private theorem alt_part {j : Fin 2} {g : Space → ℝ}
    (hf : ContDiff ℝ ∞ g) (hp : Function.Periodic g (turn j))
    (mass : IntegrableOn (fun z => ‖mixed spatialAxis α g z‖^2) cylinder) :
    IntegrableOn (fun z => ‖mixed spatialAxis α (primitive j g) z‖^2) cylinder := by
  rw [primitive]
  refine sweep_square (α := α) (j := j) (f := g) (A := period) hf hp mass
    (contDiff_id.mul contDiff_const) ?_
  intro t ht
  change |t * period| ≤ period
  rw [abs_of_nonneg (mul_nonneg ht.1 period_pos.le)]
  exact mul_le_of_le_one_left period_pos.le ht.2

private theorem avg_part {j : Fin 2} {g : Space → ℝ}
    (hf : ContDiff ℝ ∞ g) (hp : Function.Periodic g (turn j))
    (mass : IntegrableOn (fun z => ‖mixed spatialAxis α g z‖^2) cylinder) :
    IntegrableOn (fun z => ‖mixed spatialAxis α (mean j g) z‖^2) cylinder := by
  rw [mean]
  exact sweep_square (α := α) (j := j) (f := g) (A := 1) hf hp mass contDiff_const (by simp)

private theorem assembly {u v : Space → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (mu : IntegrableOn (fun z => ‖mixed spatialAxis α u z‖^2) cylinder)
    (mv : IntegrableOn (fun z => ‖mixed spatialAxis α v z‖^2) cylinder) :
    IntegrableOn (fun z => ‖cylinderJet α ((put 1 ∘ u)+(put 2 ∘ v)) z‖^2) cylinder :=
  pair_square (α := α) (f := put 1 ∘ u) (g := put 2 ∘ v)
    ((put 1).contDiff.comp hu) ((put 2).contDiff.comp hv)
    (linear_square (α := α) (f := u) (put 1) hu mu)
    (linear_square (α := α) (f := v) (put 2) hv mv)

theorem repair_word (smooth : ContDiff ℝ ∞ ξ) (loop : Periods ξ)
    (mass : IntegrableOn (datumDensity N ξ) cylinder) (hα : α.length ≤ N) :
    IntegrableOn (fun z => ‖cylinderJet α (repair ξ) z‖^2) cylinder := by
  have hb := component_smooth 0 smooth
  have mb := component_part smooth mass hα
  have mm := avg_part (α := α) hb (component_periodic 0 loop 0) mb
  have mf := alt_part (α := α) hb (component_periodic 0 loop 0) mb
  have ms := alt_part (α := α) (j := 1) (mean_smooth 0 hb)
    (sweep_periodic 0 (fun _ => 1) (component_periodic 0 loop 1)) mm
  unfold repair first second
  exact assembly (α := α) (primitive_smooth 0 hb)
    (primitive_smooth 1 (mean_smooth 0 hb)) mf ms

theorem repair_mass (smooth : ContDiff ℝ ∞ ξ) (loop : Periods ξ)
    (mass : IntegrableOn (datumDensity N ξ) cylinder) :
    IntegrableOn (datumDensity N (repair ξ)) cylinder := by
  have integrable (i : Orders N) (_ : i ∈ (Finset.univ : Finset (Orders N))) :
      Integrable (fun z => ‖cylinderJet (List.ofFn i.2) (repair ξ) z‖^2)
        (volume.restrict cylinder) :=
    repair_word smooth loop mass (by rw [List.length_ofFn]; exact Nat.le_of_lt_succ i.1.isLt)
  exact integrable_finset_sum Finset.univ integrable

end MHDFourCusp.MHD.CartesianEnergy.Solenoidal
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.repair_mass
