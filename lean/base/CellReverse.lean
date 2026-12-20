import CellStrong

/-!
# From convergence of the spatial derivatives to convergence in mass

There are only finitely many spatial words of order at most N+1. Thus
convergence in L² for each word determines the limit of the mass of
two families. Taking the product of the two index filters allows the
indices to tend to infinity independently. When the limiting derivatives
agree, this gives the Cauchy estimate, also for the interleaved sequence.
-/
namespace Cusp.Reg
open Filter Set Strip MeasureTheory
open scoped ContDiff Topology

variable {D : Type*} {κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} [Fintype κ] [DecidableEq κ]
  (e : κ → D) (t : κ) (N : ℕ) (lo up : Point n)
  (o : ℝ → D) (L : Point n →L[ℝ] D) (s : ℝ)

theorem mass_tendsto_of_jets {ι : Type*} (l : Filter ι) (f g : ι → D → E)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (J K : List κ → Lp E 2 (Cell.cellVolume lo up))
    (first : ∀ α ∈ Cell.spatialWords t (N+1),
      Tendsto (fun i => smoothJet e lo up o L s (f i) (hf i) α) l (𝓝 (J α)))
    (second : ∀ α ∈ Cell.spatialWords t (N+1),
      Tendsto (fun i => smoothJet e lo up o L s (g i) (hg i) α) l (𝓝 (K α))) :
    Tendsto (fun i => mass e t N lo up o L (f i) (g i) s) l
      (𝓝 (∑ α ∈ Cell.spatialWords t (N+1), ‖J α - K α‖^2)) := by
  have total : Tendsto (fun i => ∑ α ∈ Cell.spatialWords t (N+1),
      ‖smoothJet e lo up o L s (f i) (hf i) α - smoothJet e lo up o L s (g i) (hg i) α‖^2)
      l (𝓝 (∑ α ∈ Cell.spatialWords t (N+1), ‖J α - K α‖^2)) :=
    tendsto_finset_sum _ fun α hα => ((first α hα).sub (second α hα)).norm.pow 2
  exact total.congr' (Eventually.of_forall fun i =>
    (mass_eq_jet_sum e t N lo up o L s _ _ (hf i) (hg i)).symm)

theorem mass_cauchy_of_jets (fᵢ : ℕ → D → E) (hf : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (J : List κ → Lp E 2 (Cell.cellVolume lo up))
    (jets : ∀ α ∈ Cell.spatialWords t (N+1),
      Tendsto (fun i => smoothJet e lo up o L s (fᵢ i) (hf i) α) atTop (𝓝 (J α))) :
    ∀ ζ : ℝ, 0 < ζ → ∃ h : ℕ, ∀ i ≥ h, ∀ j ≥ h,
      mass e t N lo up o L (fᵢ i) (fᵢ j) s ≤ ζ := by
  have conv := mass_tendsto_of_jets e t N lo up o L s
    ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ))
    (fun p => fᵢ p.1) (fun p => fᵢ p.2) (fun p => hf p.1) (fun p => hf p.2) J J
    (fun α hα => (jets α hα).comp tendsto_fst)
    (fun α hα => (jets α hα).comp tendsto_snd)
  simp only [prod_atTop_atTop_eq, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero] at conv
  intro ζ hζ
  exact eventually_atTop_prod_self'.mp (conv.eventually_le_const hζ)

theorem mass_eventually_of_jets (fᵢ : ℕ → D → E) (hf : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (J : List κ → Lp E 2 (Cell.cellVolume lo up))
    (jets : ∀ α ∈ Cell.spatialWords t (N+1),
      Tendsto (fun i => smoothJet e lo up o L s (fᵢ i) (hf i) α) atTop (𝓝 (J α)))
    (base : D → E) (hb : ContDiff ℝ ∞ base) {B : ℝ}
    (bound : (∑ α ∈ Cell.spatialWords t (N+1),
      ‖J α - smoothJet e lo up o L s base hb α‖^2) < B) :
    ∀ᶠ i in atTop, mass e t N lo up o L (fᵢ i) base s ≤ B :=
  (mass_tendsto_of_jets e t N lo up o L s atTop fᵢ (fun _ => base) hf (fun _ => hb)
    J (smoothJet e lo up o L s base hb) jets
    (fun _ _ => tendsto_const_nhds)).eventually_le_const bound

theorem mass_interleave_of_jets (fᵢ : ℕ → D → E) (hf : ∀ i, ContDiff ℝ ∞ (fᵢ i))
    (gᵢ : ℕ → D → E) (hg : ∀ i, ContDiff ℝ ∞ (gᵢ i))
    (J : List κ → Lp E 2 (Cell.cellVolume lo up))
    (jets : ∀ α ∈ Cell.spatialWords t (N+1),
      Tendsto (fun i => smoothJet e lo up o L s (fᵢ i) (hf i) α) atTop (𝓝 (J α)))
    (jets' : ∀ α ∈ Cell.spatialWords t (N+1),
      Tendsto (fun i => smoothJet e lo up o L s (gᵢ i) (hg i) α) atTop (𝓝 (J α))) :
    let F := fun i : ℕ => if i%2 = 0 then fᵢ (i/2) else gᵢ (i/2)
    ∀ ζ : ℝ, 0 < ζ → ∃ h : ℕ, ∀ i ≥ h, ∀ j ≥ h,
      mass e t N lo up o L (F i) (F j) s ≤ ζ := by
  intro F
  have hF (i) : ContDiff ℝ ∞ (F i) := by
    unfold F
    split
    · exact hf _
    · exact hg _
  refine mass_cauchy_of_jets e t N lo up o L s F hF J ?_
  intro α hα
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (jets α hα) ε hε).and
    (Metric.tendsto_nhds.mp (jets' α hα) ε hε))
  filter_upwards [eventually_ge_atTop (2*k)] with i hi
  have both := hk (i/2) (by omega)
  by_cases even : i%2 = 0
  · simpa only [F,if_pos even] using both.1
  · simpa only [F,if_neg even] using both.2

end Cusp.Reg
