import MHDFourCusp.PressureSourceTwoPointBound
import MHDFourCusp.PressureTwoPointSampleCost
import MHDFourCusp.PressureCoreBadWeighted

/-! The two fixed sample estimates and the sole normal correction
use the same lower-column norm on the physical slice. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp Set Commutator
open PressureRows (Chart Eigen)
open Recovery.Product (Data power lossTerm lowerCost lower_mem)
open scoped BigOperators

def twoPointBadCost (N : ℕ) (D G B : ℝ) :=
  (2 : ℝ)^N * (2^N *
    ((∑ l ∈ Finset.range (N+1), (Fintype.card (OrderedFinpartition l) : ℝ)) *
      (D * (G * B^(N+3)))))

theorem twoPointBad_compat_zero {q : Chart} {x : Point} {e : Eigen}
    (h : Smooth q x) (hr : (symbols e).RegularAt (state q x)) (α : Word) :
    (terms 1 α (badOp e ∘ state q) (gradient (state q)) x).2 = 0 := by
  change (ContinuousLinearMap.snd ℝ State PressureRows.Bundle)
    (terms 1 α (badOp e ∘ state q) (gradient (state q)) x) = 0
  rw [terms,map_list_sum,List.map_map]
  have hz (l : List (Word × Word)) :
      (l.map (fun s => (jet s.1 (badOp e ∘ state q) x
        (jet s.2 (gradient (state q)) x)).2)).sum = 0 := by
    induction l with
    | nil => rfl
    | cons s l ih => rw [List.map_cons,List.sum_cons,bad_term h hr,ih,zero_add]
  exact hz (splits 1 α)

theorem weighted_power_matches (α : Word) : power α = Products.power α := by
  rw [Recovery.Product.power,StripNorm.lowPower,Top.count_eq]
  rfl

theorem source_two_point_paid {e : Eigen} {q : Chart} {x : Point} {Ω : Set Q}
    {N : ℕ} {m U P T ε B G D : ℝ} (d : Data q N m U x)
    (he : 0 < ε) (hε : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hr : (symbols e).RegularAt (state q x)) (hz : state q x ∈ Ω)
    (hd : Products.Derivatives Ω N D (speedByResidual e))
    (hsample : SampleCosts e Ω N U P) (hT : 0 ≤ T)
    (hy : ∀ β ∈ Hierarchy.lower N, m ^ power β * ‖jet β (state q) x‖ ≤ T)
    (hS : Products.Sup N m B (state q) x) (hG : 1 ≤ G)
    (hscale : m ^ (1/10 : ℝ) ≤ G*ε)
    (hz₀ : ‖hSlot (state q x)‖ ≤ B)
    (hsmall : ∀ β : Word, β.length ≤ 13 → ‖hSlot (jet β (state q) x)‖ ≤ B*ε)
    {α : Word} (hα : α ∈ Hierarchy.lower N) :
    m ^ power α * ‖project (error α (operator q.e) (forcing q.e) (state q) x)‖ ≤
      (3*lowerCost N U P + twoPointBadCost N D G B) * (T + lossTerm q N m x) := by
  obtain ⟨h₁,h₂⟩ := hsample.pair_paid d hr hz hT hy hα
  have hlen : α.length ≤ N := (Hierarchy.below hα).le
  have hbad := bad_weighted d.smooth hr hd hz hS hlen d.pos d.small he hG hT
    hscale (fun β hb hβ => by
      rw [← weighted_power_matches]
      exact hy β (lower_mem hb (hβ.trans_lt (Hierarchy.below hα)))) hz₀ hsmall
  rw [← weighted_power_matches] at hbad
  have hb0 := twoPointBad_compat_zero d.smooth hr α
  have hnorm (v : Out) (hv : v.2 = 0) : ‖v‖ = ‖v.1‖ := by
    rw [Prod.norm_def,hv,norm_zero,max_eq_left (norm_nonneg _)]
  have hb : ε⁻¹ * (m ^ power α *
      ‖terms 1 α (badOp e ∘ state q) (gradient (state q)) x‖) ≤ twoPointBadCost N D G B*T := by
    rw [hnorm _ hb0]
    convert hbad using 1 <;> (try unfold twoPointBadCost) <;> ring
  have hC₀ : 0 ≤ lowerCost N U P := by
    have := hsample.nonneg
    have := d.nonneg
    unfold lowerCost Recovery.Product.pairCost
    positivity
  have hK₀ : 0 ≤ twoPointBadCost N D G B := by
    have := hd.pos
    have := hS.one
    unfold twoPointBadCost
    positivity
  rw [project_apply]
  change m ^ power α * ‖((source q α x).v,(source q α x).compat)‖ ≤ _
  exact source_two_point_bound he hε d.smooth heq α (Real.rpow_nonneg d.pos.le _)
    hC₀ hK₀ hT d.loss_nonneg h₁ h₂ hb

end MHDFourCusp.MHD.PressureWord.CoreProjection

#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.source_two_point_paid
