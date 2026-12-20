import FriedrichsJetUniformSup
import FriedrichsSmoothRepresentative

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Filter
open scoped ContDiff Topology
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Two surplus L² jets give joint continuity, without evaluating an
L² class at a point and without joint estimates on the mollifier. -/
theorem cylinderJet_joint_continuous_on (s : Set ℝ) (hs : IsOpen s)
    (u : ℝ → Cylinder3 p q → E) (W : List (Fin 3) → ℝ → L2Cylinder p q E)
    (hU : ∀ t ∈ s, ContDiff ℝ ∞ (u t ∘ cover3)) (α : List (Fin 3))
    (hW : ∀ t ∈ s, ∀ β, β.length ≤ 2 →
      (⇑(W (α++β) t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax (α++β) (u t))
    (hC : ∀ β, β.length ≤ 2 → ContinuousOn (W (α++β)) s) :
    ContinuousOn (fun z : ℝ × Cylinder3 p q => cylinderJet ax α (u z.1) z.2) (s ×ˢ univ) := by
  obtain ⟨A,hA,hSup⟩ := cylinderJet_sup_difference (p := p) (q := q) (E := E)
  intro z hz
  suffices H : ContinuousAt (fun z : ℝ × Cylinder3 p q => cylinderJet ax α (u z.1) z.2) z from
    H.continuousWithinAt
  rw [Metric.continuousAt_iff']
  intro ε hε
  let δ := ε/(2*(A+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ht : ∀ᶠ t in 𝓝 z.1, t ∈ s ∧ ∀ β ∈ StripNorm.words (Fin 3) 2,
      ‖W (α++β) t - W (α++β) z.1‖ ≤ δ := by
    refine (show ∀ᶠ t in 𝓝 z.1, t ∈ s from hs.mem_nhds hz.1).and ((StripNorm.words (Fin 3) 2).eventually_all.mpr (fun β hβ => ?_))
    have h := (hC β (StripNorm.mem_words.mp hβ) z.1 hz.1).continuousAt (hs.mem_nhds hz.1)
    rw [Metric.continuousAt_iff'] at h
    exact (h δ hδ).mono (fun t ht => by exact (by simpa only [dist_eq_norm] using ht : ‖W (α++β) t - W (α++β) z.1‖ < δ).le)
  have htc := continuous_fst.continuousAt.tendsto.eventually ht
  have hx : Continuous (cylinderJet ax α (u z.1)) :=
    continuous_of_continuous_cylinder_lift _ ((cylinderJet_comp_cover_smooth ax α _ (hU z.1 hz.1)).continuous)
  have hxc : ContinuousAt (fun y : ℝ × Cylinder3 p q => cylinderJet ax α (u z.1) y.2) z :=
    hx.continuousAt.comp continuous_snd.continuousAt
  rw [Metric.continuousAt_iff'] at hxc
  filter_upwards [htc,hxc (ε/2) (by positivity)] with y hy hyx
  have hdiff := hSup (u y.1) (u z.1) (hU _ hy.1) (hU _ hz.1) α
    (fun β => W β y.1) (fun β => W β z.1) δ hδ.le
    (hW _ hy.1) (hW _ hz.1) (fun β hβ => hy.2 β (StripNorm.mem_words.mpr hβ)) y.2
  rw [dist_eq_norm] at hyx
  have ha : A*δ < ε/2 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  rw [dist_eq_norm]
  have ht' := norm_sub_le (cylinderJet ax α (u y.1) y.2 - cylinderJet ax α (u z.1) y.2)
    (-(cylinderJet ax α (u z.1) y.2 - cylinderJet ax α (u z.1) z.2))
  rw [sub_neg_eq_add, sub_add_sub_cancel, norm_neg] at ht'
  exact ht'.trans_lt (by linarith)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderJet_joint_continuous_on
