import Derivatives

/-!
# Recovering both graph equations from the physical balance

The graph equation multiplied by J contains the label derivative of U.
Substituting F = R + JV and using MR = 0 extracts a factor J from MF.
The normalization ℓF = 1 determines the position speed before we cancel
J to obtain the state equation. All hypotheses on the physical fields
are local to the point of evaluation.
-/
namespace Cusp.FromGraph
open Filter Frame Normal
open scoped Topology
noncomputable section

variable {ι E κ D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The physical equation in graph coordinates after multiplication
by the spacing. The derivative of U is still the actual label derivative. -/
def Pulled [Fintype ι] (e : κ → D) (t a : κ) (s : Symbols ι E)
    (u : D → Q ι E) (Φ : D → ℝ) (z : D) : Prop :=
  (u z).2.1.1 • (Chain.mixed e [t] (fun w => (u w).1) z +
    ∑ i, s.D i (u z).1 ((u z).2.2.2 i)) +
    (s.M (Symbols.uk (u z)) +
      (s.Λ (Symbols.uk (u z)) - Chain.mixed e [t] Φ z) • ContinuousLinearMap.id ℝ E)
      (Chain.mixed e [a] (fun w => (u w).1) z) = 0

/-- Project onto the fixed label. This step still makes sense at J = 0. -/
theorem balance_speed {ℓ : E →L[ℝ] ℝ} {J Λ b : ℝ} {Ut G F : E}
    (ht : ℓ Ut = 0) (hf : ℓ F = 1)
    (hb : J • (Ut + G) + (Λ - b) • F = 0) : Λ - b = J * (-ℓ G) := by
  have he := congrArg ℓ hb
  rw [map_add, map_smul, map_add, ht, zero_add, map_smul, hf,
    smul_eq_mul, smul_eq_mul, mul_one, map_zero] at he
  rw [mul_neg]
  exact eq_neg_of_add_eq_zero_right he

/-- Here B stands for the transverse sum. Nonvanishing of the spacing
is used only to infer the value of the time derivative of U. -/
theorem solve_pulled {M : E →L[ℝ] E} {ℓ : E →L[ℝ] ℝ} {J Λ b : ℝ} {Ut R V B : E}
    (hJ : J ≠ 0) (ht : ℓ Ut = 0) (hr : ℓ R = 1) (hv : ℓ V = 0) (hm : M R = 0)
    (he : J • (Ut + B) + (M + (Λ - b) • ContinuousLinearMap.id ℝ E) (R + J • V) = 0) :
    let G := M V + B
    let σ := -ℓ G
    Ut = -G - σ • (R + J • V) ∧ b = Λ - J * σ := by
  have hf : ℓ (R + J • V) = 1 := by rw [map_add, map_smul, hr, hv, smul_zero, add_zero]
  have hb : J • (Ut + (M V + B)) + (Λ - b) • (R + J • V) = 0 := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_add, map_smul, hm, zero_add,
      ← add_assoc, ← smul_add] at he
    rw [add_comm (M V), ← add_assoc]
    exact he
  have hs := balance_speed ht hf hb
  refine ⟨?_, by rw [← hs, sub_sub_cancel]⟩
  rw [hs, mul_smul, ← smul_add] at hb
  have hz := (smul_eq_zero.mp hb).resolve_left hJ
  rw [add_assoc] at hz
  rw [eq_neg_of_add_eq_zero_left hz, neg_add, sub_eq_add_neg]

variable [Fintype ι] [DecidableEq ι] {e : κ → D} {t a : κ} {y : ι → κ}
  {s : Symbols ι E} {u v : D → Q ι E} {Φ : D → ℝ} {x : D}

/-- The two identities are obtained throughout a neighborhood, as
required to differentiate the graph equations at x. The normalization
on the symbol space is pulled back by continuity of the actual graph. -/
theorem Compatible.evolution (h : Compatible e a y s u v Φ x) (hM : s.ShiftedAt (u x))
    (hJ : ∀ᶠ z in 𝓝 x, (u z).2.1.1 ≠ 0)
    (hl : ∀ᶠ z in 𝓝 x, s.ℓ (Chain.mixed e [t] (fun w => (u w).1) z) = 0)
    (hR : ∀ᶠ z in 𝓝 x, s.M (Symbols.uk (u z)) (s.R (Symbols.uk (u z))) = 0)
    (he : ∀ᶠ z in 𝓝 x, Pulled e t a s u Φ z) : Evolution e t a y s u v Φ x := by
  have hu := h.graph_at.continuousAt
  have hk : ContinuousAt (fun z => Symbols.uk (u z)) x := hu.fst.prodMk hu.snd.fst.snd
  have hn : ∀ᶠ z in 𝓝 x, s.ℓ (s.R (Symbols.uk (u z))) = 1 := hk.eventually h.normalized
  have both : ∀ᶠ z in 𝓝 x,
      Chain.mixed e [t] (fun w => (u w).1) z =
        -Compatible.flux s (u z) - (s.coeff (u z)).σ • longitudinal s (u z) ∧
      Chain.mixed e [t] Φ z = s.Λ (Symbols.uk (u z)) - (u z).2.1.1 * (s.coeff (u z)).σ := by
    filter_upwards [hJ, hl, hn, h.fixed, hR, he, h.state_a] with z hj ht hr hv hm hp ha
    rw [Pulled, ha] at hp
    exact solve_pulled hj ht hr hv hm hp
  exact ⟨h, hM, both.mono fun _ hz => hz.1, both.mono fun _ hz => hz.2⟩

end
end Cusp.FromGraph
