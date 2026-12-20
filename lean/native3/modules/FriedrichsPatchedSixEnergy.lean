import FriedrichsStableEnergy
import FriedrichsRepoPatchedCylinder

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Filter
open scoped ContDiff Topology ENNReal InnerProductSpace
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "sw" => StripNorm.words (Fin 3) 6
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def trueSixDensity (U : Cylinder3 p q → E) (x : Cylinder3 p q) : ℝ :=
  ∑ β ∈ sw, ‖cylinderJet ax β U x‖ ^ 2

theorem trueSixDensity_nonneg (U : Cylinder3 p q → E) (x : Cylinder3 p q) :
    0 ≤ trueSixDensity U x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem trueSixDensity_of_rep {U : Cylinder3 p q → E}
    (J : List (Fin 3) → L2Cylinder p q E)
    (hJ : ∀ β, β.length ≤ 6 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β U) :
    Integrable (trueSixDensity U) ∧ ∫ x, trueSixDensity U x = ∑ β ∈ sw, ‖J β‖^2 := by
  let g := fun β : List (Fin 3) => fun x => ⟪J β x,J β x⟫_ℝ
  have hg (β : List (Fin 3)) : Integrable (g β) := L2.integrable_inner (J β) (J β)
  have he (β : List (Fin 3)) (hb : β ∈ sw) :
      g β =ᵐ[volume] (fun x => ‖cylinderJet ax β U x‖^2) := by
    filter_upwards [hJ β (StripNorm.mem_words.mp hb)] with x hx
    change ⟪J β x,J β x⟫_ℝ = _
    rw [hx,real_inner_self_eq_norm_sq]
  have hh (β : List (Fin 3)) (hb : β ∈ sw) := (hg β).congr (he β hb)
  refine ⟨integrable_finset_sum _ hh, ?_⟩
  change (∫ x, ∑ β ∈ sw, ‖cylinderJet ax β U x‖^2) = _
  rw [integral_finset_sum _ hh]
  apply Finset.sum_congr rfl
  intro β hb
  rw [← integral_congr_ae (he β hb), ← L2.inner_def,real_inner_self_eq_norm_sq]

/-- For exact solutions glued on expanding cores, the full six-jet
spatial density is integrable and obeys the same bound. -/
theorem actual_patch_six_bound
    (U : ℝ × Cylinder3 p q → E) (V : ℕ → ℝ × Cylinder3 p q → E)
    (f : Cylinder3 p q → E) (J : ℕ → List (Fin 3) → ℝ → L2Cylinder p q E)
    (t T : ℝ) (hT : 0 ≤ T)
    (hJ : ∀ n β, β.length ≤ 6 → (⇑(J n β t) : Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax β (fun x => V n (t,x) - f x))
    (hEn : ∀ n, (∑ β ∈ sw, ‖J n β t‖^2) ≤ T)
    (hEq : ∀ x : Point 2, ∀ n : ℕ, |x 0| < n →
      (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)) =ᶠ[𝓝 (t,x)]
        (fun z : ℝ × Point 2 => V n (z.1,cover3 z.2))) :
    Integrable (trueSixDensity (fun x => U (t,x) - f x)) ∧
      ∫ x, trueSixDensity (fun y => U (t,y) - f y) x ≤ T := by
  let ρ := trueSixDensity (fun x => U (t,x) - f x)
  let ρn := fun n => trueSixDensity (fun x => V n (t,x) - f x)
  have hρn (n : ℕ) := trueSixDensity_of_rep (J n · t) (hJ n)
  have he (x : Cylinder3 p q) : ∀ᶠ n in atTop, ρn n x = ρ x := by
    let y := cylinderSection x
    obtain ⟨k,hk⟩ := exists_nat_gt |y 0|
    filter_upwards [eventually_ge_atTop k] with n hn
    have hn' : |y 0| < n := hk.trans_le (by exact_mod_cast hn)
    have hh := hEq y n hn'
    let i := fun z : Point 2 => (t,z)
    have hi : ContinuousAt i y := (continuous_const.prodMk continuous_id).continuousAt
    have hv : (fun z => U (t,cover3 z)) =ᶠ[𝓝 y] (fun z => V n (t,cover3 z)) :=
      hi.tendsto.eventually hh
    have hdiff : (fun z => U (t,cover3 z) - f (cover3 z)) =ᶠ[𝓝 y]
        (fun z => V n (t,cover3 z) - f (cover3 z)) :=
      hv.mono (fun z hz => congrArg (fun a => a - f (cover3 z)) hz)
    unfold ρn ρ trueSixDensity
    exact Finset.sum_congr rfl (fun β _ =>
      congrArg (fun a : E => ‖a‖^2) (Cusp.Germ.mixed_eventuallyEq ax β hdiff).eq_of_nhds.symm)
  let F := fun n x => ENNReal.ofReal (ρn n x)
  let G := fun x => ENNReal.ofReal (ρ x)
  have hFm : ∀ n, AEMeasurable (F n) volume := fun n => (hρn n).1.aemeasurable.ennreal_ofReal
  have hGe : ∀ x, ∀ᶠ n in atTop, F n x = G x :=
    fun x => (he x).mono (fun n hn => congrArg ENNReal.ofReal hn)
  have hGm : AEMeasurable G volume := by
    have hh (x : Cylinder3 p q) : liminf (fun n => F n x) atTop = G x :=
      (liminf_congr (hGe x)).trans (liminf_const _)
    let Fm := fun n => (hFm n).mk (F n)
    refine (Measurable.liminf (fun n => (hFm n).measurable_mk)).aemeasurable.congr ?_
    filter_upwards [ae_all_iff.mpr (fun n => (hFm n).ae_eq_mk)] with x hx
    have he : (fun n => Fm n x) = (fun n => F n x) := funext (fun n => (hx n).symm)
    change liminf (fun n => Fm n x) atTop = G x
    rw [he,hh x]
  have hG := lintegral_le_of_eventually_equal F G hFm hGe (M := ENNReal.ofReal T) (fun n => by
    change (∫⁻ x, ENNReal.ofReal (ρn n x)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hρn n).1 (Eventually.of_forall (trueSixDensity_nonneg _)),
      (hρn n).2]
    exact ENNReal.ofReal_le_ofReal (hEn n))
  have hg : Integrable (fun x => (G x).toReal) :=
    integrable_toReal_of_lintegral_ne_top hGm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG)
  have e : (fun x => (G x).toReal) = ρ :=
    funext fun x => ENNReal.toReal_ofReal (trueSixDensity_nonneg _ x)
  rw [e] at hg
  refine ⟨hg,?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hT, ofReal_integral_eq_lintegral_ofReal hg
    (Eventually.of_forall (trueSixDensity_nonneg _))]
  exact hG

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.actual_patch_six_bound

namespace Cusp.LocalConstruction
open MeasureTheory Strip
open scoped ContDiff
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "sw" => StripNorm.words (Fin 3) 6
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]

theorem trueSix_memLp (u : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (hI : Integrable (trueSixDensity u)) (β : List (Fin 3)) (hβ : β.length ≤ 6) :
    MemLp (cylinderJet ax β u) 2 volume := by
  have hM : AEStronglyMeasurable (cylinderJet ax β u) volume :=
    (continuous_of_continuous_cylinder_lift _ (cylinderJet_comp_cover_smooth ax β u hu).continuous).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hM).mpr
  apply hI.mono' (hM.norm.pow 2)
  filter_upwards with x
  change ‖‖cylinderJet ax β u x‖ ^ 2‖ ≤ trueSixDensity u x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact Finset.single_le_sum (fun a _ => sq_nonneg ‖cylinderJet ax a u x‖)
    (StripNorm.mem_words.mpr hβ)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.trueSix_memLp
