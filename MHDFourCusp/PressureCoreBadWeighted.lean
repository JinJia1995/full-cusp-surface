import MHDFourCusp.PressureCoreBadAggregate
import MHDFourCusp.PressureBadMonomial

/-! Fixed-cost bad row, from the existing lower jet majorant.
The caller supplies the on-prefix compact range and residual strip bounds. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp Chain Commutator
open PressureRows (Chart Eigen)
open scoped BigOperators

theorem bad_weighted {q : Chart} {x : Point} {e : Eigen} {α : Word}
    {N : ℕ} {μ ε B K T D : ℝ} {Ω : Set Q}
    (h : Smooth q x) (hr : (symbols e).RegularAt (state q x))
    (hd : Products.Derivatives Ω N D (speedByResidual e)) (hz : state q x ∈ Ω)
    (hS : Products.Sup N μ B (state q) x) (hα : α.length ≤ N)
    (hm : 0 < μ) (hm₁ : μ ≤ 1) (he : 0 < ε) (hK : 1 ≤ K) (hT : 0 ≤ T)
    (hscale : μ ^ (1/10 : ℝ) ≤ K*ε)
    (hpool : ∀ β : Word, 0 < β.length → β.length ≤ α.length →
      μ ^ Products.power β * ‖jet β (state q) x‖ ≤ T)
    (hz₀ : ‖hSlot (state q x)‖ ≤ B)
    (hsmall : ∀ β : Word, β.length ≤ 13 →
      ‖hSlot (jet β (state q) x)‖ ≤ B*ε) :
    (ε⁻¹ * μ ^ Products.power α) *
      ‖(terms 1 α (badOp e ∘ state q) (gradient (state q)) x).1‖ ≤
        (2 : ℝ)^N * (2^N *
          ((∑ l ∈ Finset.range (N+1), (Fintype.card (OrderedFinpartition l) : ℝ)) *
            (D * (K * (T * B^(N+3)))) )) := by
  have hB := zero_le_one.trans hS.one
  have h₁ (u : Q) : ‖hSlot u‖ ≤ ‖u‖ :=
    (norm_snd_le u.2).trans (norm_snd_le u)
  have h₂ (u : Q) : ‖vSlot u‖ ≤ ‖hSlot u‖ := norm_fst_le _
  rw [bad_terms_v h hr]
  apply badExpanded_pay hα (by positivity) (by have := hd.pos; positivity)
  intro s hs u hu c
  let ν := normalIndex :: s.2
  let I := Fin 2 ⊕ Fin c.length
  let j : I := .inl 0
  let k : I := .inl 1
  let b := DotMHD.NormalAggregation.factors u.1 u.2 ν c
  let g := Sum.elim (fun r : Fin 2 => if r = 0 then ‖hSlot (jet u.2 (state q) x)‖
      else ‖vSlot (jet ν (state q) x)‖)
      (fun r : Fin c.length => ‖jet (block u.1 c r) (state q) x‖)
  have hg (l : I) : 0 ≤ g l := by cases l <;> simp [g,apply_ite, norm_nonneg]
  have hf := badFactor_words α s.1 s.2 u.1 u.2 hs hu c
  have hL₁ := order_of_split hs
  have hL₂ := order_of_split hu
  have hδ : u.1.length ≤ N := by omega
  have hν : 0 < ν.length ∧ ν.length ≤ α.length := by simp only [ν,List.length_cons]; omega
  have hO (l : I) : (b l).length ≤ α.length := by
    rcases l with l | l
    · fin_cases l <;> simp [b, DotMHD.NormalAggregation.factors, hν.2] <;> omega
    · change (block u.1 c l).length ≤ _
      have hx := Finset.single_le_sum
        (s := Finset.univ) (f := fun a => (block u.1 c a).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      rw [sum_length] at hx
      change (block u.1 c l).length ≤ u.1.length at hx
      omega
  have hJet (l : I) : g l ≤ ‖jet (b l) (state q) x‖ := by
    rcases l with l | l
    · fin_cases l <;> simp [b,g,DotMHD.NormalAggregation.factors]
      · exact h₁ _
      · exact (h₂ _).trans (h₁ _)
    · exact le_rfl
  have hZero (l : I) (hl : (b l).length = 0) : g l ≤ B := by
    rcases l with l | l
    · fin_cases l
      · change u.2.length = 0 at hl
        have hnil := List.length_eq_zero_iff.mp hl
        simpa [g,hnil,jet] using hz₀
      · simp [b,DotMHD.NormalAggregation.factors,ν] at hl
    · exact False.elim ((Nat.ne_of_gt (block_pos u.1 c l)) hl)
  have hSmall' (l : I) (hl : l=j ∨ l=k) (hw : (b l).length ≤ 13) :
      g l ≤ B*ε := by
    rcases hl with rfl | rfl
    · exact hsmall _ hw
    · exact (h₂ _).trans (hsmall _ hw)
  have hpaid := Products.bad_monomial_paid (S := Finset.univ) (b := b) (g := g) hS
    hm hm₁ he hK hT hscale (Finset.mem_univ j) (Finset.mem_univ k)
    (fun hh => (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj hh)) hν.1 hα hf.1.le hf.2.le
    (fun l _ => hO l) (fun l _ => hg l) (fun l _ _ => hJet l)
    (fun l _ => hZero l) (fun l _ hl => hpool _ hl (hO l))
    (fun l _ => hSmall' l)
  have hcount : (Finset.univ : Finset I).card + 1 ≤ N+3 := by
    rw [Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    have := c.length_le
    omega
  have hnorm := badStateSummand_norm hd hz s.2 u.1 u.2 c hδ
  calc
    _ ≤ (ε⁻¹ * μ^Products.power α) * (D * ∏ l : I, g l) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = D * (ε⁻¹ * (μ^Products.power α * ∏ l : I, g l)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hpaid.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS.one hcount) hT)
      (zero_le_one.trans hK))) hd.pos

end MHDFourCusp.MHD.PressureWord.CoreProjection
