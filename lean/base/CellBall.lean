import CellReverse
import ValuePair

/-!
# Smooth approximation inside a closed mass ball

If an approximant exceeds the prescribed radius, we shorten its
difference from the base by a constant factor. The same factor acts on
all spatial derivatives. The mass converges to the squared norm of the
limiting difference, so the factors converge to one even when the limit
lies on the boundary of the ball.
-/
namespace Cusp.Reg
open Filter Set Strip MeasureTheory Chain
open scoped Topology ContDiff

variable {D : Type*} {κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem smoothJet_scale (e : κ → D) (lo up : Point n) (o : ℝ → D)
    (L : Point n →L[ℝ] D) (s : ℝ) {f g base : D → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hb : ContDiff ℝ ∞ base)
    {c : ℝ} (eq : ∀ x, g x = base x + c • (f x - base x)) (α : List κ) :
    smoothJet e lo up o L s g hg α - smoothJet e lo up o L s base hb α =
      c • (smoothJet e lo up o L s f hf α - smoothJet e lo up o L s base hb α) := by
  let p := c • ContinuousLinearMap.id ℝ E
  have diff : g - base = p ∘ (f - base) := by
    funext x
    exact sub_eq_iff_eq_add'.mpr (eq x)
  unfold smoothJet
  rw [← MemLp.toLp_sub,← MemLp.toLp_sub,← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (Eventually.of_forall ?_)
  intro z
  let x := liftCell lo up o L s z
  change (mixed e α g - mixed e α base) x = p ((mixed e α f - mixed e α base) x)
  rw [← mixed_sub e α hg hb,← mixed_sub e α hf hb,diff]
  exact ValuePair.project e α (hf.sub hb) p x

variable [Fintype κ] [DecidableEq κ]

theorem cell_ball (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
    (o : ℝ → D) (L : Point n →L[ℝ] D) (s : ℝ)
    (fᵢ : ℕ → D → E) (hf : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (J : List κ → Lp E 2 (Cell.cellVolume lo up))
    (jets : ∀ α ∈ Cell.spatialWords t (N+1),
      Tendsto (fun i => smoothJet e lo up o L s (fᵢ i) (hf i) α) atTop (𝓝 (J α)))
    (base : D → E) (hb : ContDiff ℝ ∞ base) {R : ℝ} (hR : 0 < R)
    (bound : (∑ α ∈ Cell.spatialWords t (N+1),
      ‖J α - smoothJet e lo up o L s base hb α‖^2) ≤ R^2) :
    ∃ (g : ℕ → D → E) (hg : ∀ i, ContDiff ℝ ∞ (g i)),
      (∃ c : ℕ → ℝ, ∀ i x, g i x = base x + c i • (fᵢ i x - base x)) ∧
      (∀ i, mass e t N lo up o L (g i) base s ≤ R^2) ∧
      (∀ α ∈ Cell.spatialWords t (N+1),
        Tendsto (fun i => smoothJet e lo up o L s (g i) (hg i) α) atTop (𝓝 (J α))) := by
  let m := fun i => mass e t N lo up o L (fᵢ i) base s
  let q := fun i => max R (Real.sqrt (m i))
  let c := fun i => R / q i
  let g := fun i x => base x + c i • (fᵢ i x - base x)
  have hg (i) : ContDiff ℝ ∞ (g i) := hb.add (((hf i).sub hb).const_smul (c i))
  have scale (i) := smoothJet_scale e lo up o L s (hf i) (hg i) hb
    (c := c i) (fun _ => rfl)
  refine ⟨g,hg,⟨c,fun _ _ => rfl⟩,?_,?_⟩
  · intro i
    have hq : 0 < q i := hR.trans_le (le_max_left _ _)
    have small : m i ≤ (q i)^2 := (Real.sqrt_le_iff.mp
      (show Real.sqrt (m i) ≤ q i from le_max_right _ _)).2
    calc
      mass e t N lo up o L (g i) base s = (c i)^2 * m i := by
        unfold m
        rw [mass_eq_jet_sum e t N lo up o L s _ _ (hg i) hb,
          mass_eq_jet_sum e t N lo up o L s _ _ (hf i) hb,Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [scale i α,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      _ ≤ (c i)^2 * (q i)^2 := mul_le_mul_of_nonneg_left small (sq_nonneg _)
      _ = R^2 := by rw [← mul_pow,show c i * q i = R from div_mul_cancel₀ _ hq.ne']
  · let V := smoothJet e lo up o L s base hb
    have total := mass_tendsto_of_jets e t N lo up o L s atTop fᵢ (fun _ => base)
      hf (fun _ => hb) J V jets (fun _ _ => tendsto_const_nhds)
    have qlim : Tendsto q atTop (𝓝 R) := by
      have maxlim := (tendsto_const_nhds (x := R)).max total.sqrt
      rw [max_eq_left (Real.sqrt_le_iff.mpr ⟨hR.le,bound⟩)] at maxlim
      exact maxlim
    have clim : Tendsto c atTop (𝓝 1) := by
      have ratio := (tendsto_const_nhds (x := R)).div qlim hR.ne'
      rw [div_self hR.ne'] at ratio
      exact ratio
    intro α hα
    have diff := (jets α hα).sub (tendsto_const_nhds (x := V α))
    have limit := (clim.smul diff).add (tendsto_const_nhds (x := V α))
    rw [one_smul,sub_add_cancel] at limit
    exact limit.congr' (Eventually.of_forall fun i =>
      (sub_eq_iff_eq_add.mp (scale i α)).symm)

end Cusp.Reg
