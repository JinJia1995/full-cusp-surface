import ConeBox
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A smooth inverse at one labelled point

We adjoin the label to the original independent variables. The first
component of the resulting map is the identity. Its derivative can
therefore be inverted by solving one scalar linear equation. This
argument does not require a choice of transverse coordinates.
-/
namespace Cusp.FromGraph
open Normal Filter
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Keep the first component and solve the second equation for the
scalar unknown. Only the derivative in the scalar direction is divided out. -/
theorem level_linear (B : D × ℝ →L[ℝ] ℝ) (hb : B (0,1) ≠ 0) :
    ∃ J : (D × ℝ) ≃L[ℝ] (D × ℝ),
      (J : (D × ℝ) →L[ℝ] (D × ℝ)) = (ContinuousLinearMap.fst ℝ D ℝ).prod B := by
  let P := ContinuousLinearMap.fst ℝ D ℝ
  let Q := ContinuousLinearMap.snd ℝ D ℝ
  let H := B.comp (P.prod (0 : (D × ℝ) →L[ℝ] ℝ))
  let R := P.prod ((B (0,1))⁻¹ • (Q-H))
  have expand (v : D) (s : ℝ) : B (v,s) = B (v,0) + s * B (0,1) := by
    have he : (v,s) = (v,0) + s • ((0,1) : D × ℝ) := by
      apply Prod.ext <;> simp
    rw [he, map_add, map_smul, smul_eq_mul]
  have left : Function.LeftInverse R (P.prod B) := by
    rintro ⟨v,s⟩
    refine Prod.ext rfl ?_
    change (B (0,1))⁻¹ * (B (v,s) - B (v,0)) = s
    rw [expand v s, add_sub_cancel_left, mul_comm s, inv_mul_cancel_left₀ hb]
  have right : Function.RightInverse R (P.prod B) := by
    rintro ⟨v,s⟩
    refine Prod.ext rfl ?_
    change B (v,(B (0,1))⁻¹ * (s - B (v,0))) = s
    rw [expand v, mul_comm _ (B (0,1)), mul_inv_cancel_left₀ hb, add_sub_cancel]
  exact ⟨ContinuousLinearEquiv.equivOfInverse (P.prod B) R left right, rfl⟩

variable [CompleteSpace D] {x : D} {l : D →L[ℝ] ℝ} {Φ₀ : ℝ}

/-- Invert the map sending the scalar parameter to its level. Evaluate
the inverse at the prescribed level as the base point varies. -/
theorem level_section {p : D → ℝ → ℝ} {c : ℝ}
    (hp : ContDiffAt ℝ ∞ (Function.uncurry p) (x,Φ₀))
    (hd : HasDerivAt (p x) c Φ₀) (hc : c ≠ 0) (hroot : p x Φ₀ = l x) :
    ∃ Φ : D → ℝ, ContDiffAt ℝ ∞ Φ x ∧ Φ x = Φ₀ ∧ ∀ᶠ z in 𝓝 x, p z (Φ z) = l z := by
  let B := fderiv ℝ (Function.uncurry p) (x,Φ₀)
  have hB : HasFDerivAt (Function.uncurry p) B (x,Φ₀) :=
    (hp.differentiableAt (by simp)).hasFDerivAt
  have line : HasDerivAt (fun r : ℝ => (x,r)) (0,1) Φ₀ :=
    (hasDerivAt_const Φ₀ x).prodMk (hasDerivAt_id' Φ₀)
  have hb : B (0,1) = c := (hB.comp_hasDerivAt Φ₀ line).unique hd
  obtain ⟨J,hJ⟩ := level_linear B (ne_of_eq_of_ne hb hc)
  let F := fun w : D × ℝ => (w.1,p w.1 w.2)
  have hF : ContDiffAt ℝ ∞ F (x,Φ₀) :=
    ((ContinuousLinearMap.fst ℝ D ℝ).contDiff.contDiffAt).prodMk hp
  have dF : HasFDerivAt F (J : (D × ℝ) →L[ℝ] (D × ℝ)) (x,Φ₀) := by
    rw [hJ]
    exact (ContinuousLinearMap.fst ℝ D ℝ).hasFDerivAt.prodMk hB
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let G := hF.localInverse (f' := J) dF hn
  have he : F (x,Φ₀) = (x,l x) := Prod.ext rfl hroot
  have hG : ContDiffAt ℝ ∞ G (x,l x) := he ▸ hF.to_localInverse (f' := J) dF hn
  have h₀ : G (x,l x) = (x,Φ₀) := he ▸ hF.localInverse_apply_image (f' := J) dF hn
  have inv : ∀ᶠ w in 𝓝 (x,l x), F (G w) = w := by
    rw [← he]
    exact (hF.hasStrictFDerivAt' dF hn).eventually_right_inverse
  have hgraph : ContDiff ℝ ∞ (fun z => (z,l z)) := contDiff_id.prodMk l.contDiff
  refine ⟨fun z => (G (z,l z)).2, (hG.comp x hgraph.contDiffAt).snd, congrArg Prod.snd h₀, ?_⟩
  filter_upwards [(hgraph.continuous.tendsto x).eventually inv] with z hz
  have hx : (G (z,l z)).1 = z := congrArg Prod.fst hz
  have hy : p (G (z,l z)).1 (G (z,l z)).2 = l z := congrArg Prod.snd hz
  rw [hx] at hy
  exact hy

variable {ι κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {a : κ} {b : Symbols ι E} {U₀ : E} {u : D → E}

theorem level_inverse (hu : ContDiff ℝ ∞ u)
    (hroot : branchLabel e a l b U₀ u x Φ₀ = l x)
    (hs : 0 < branchSlope e a l b u x Φ₀) :
    ∃ Φ : D → ℝ, ContDiffAt ℝ ∞ Φ x ∧ Φ x = Φ₀ ∧
      ∀ᶠ z in 𝓝 x, branchLabel e a l b U₀ u z (Φ z) = l z := by
  have hline : ContDiff ℝ ∞ (fun z : D × ℝ => z.1 + (z.2-l z.1) • e a) :=
    contDiff_fst.add ((contDiff_snd.sub (l.contDiff.comp contDiff_fst)).smul contDiff_const)
  have h : ContDiff ℝ ∞ (Function.uncurry (branchLabel e a l b U₀ u)) :=
    b.ℓ.contDiff.comp ((hu.comp hline).sub (contDiff_const (c := U₀)))
  exact level_section h.contDiffAt (branch_deriv hu x Φ₀) hs.ne' hroot

end
end Cusp.FromGraph
