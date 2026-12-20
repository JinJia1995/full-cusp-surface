import CostSelection

/-!
# Realizing all the numerical conditions in the energy argument

The top order is already fixed. The constants A and B are allowed
to depend on the selected multiplier and on the exterior spacing.
Only the admissible size of the entrance data depends on these two
constants.
-/
namespace Cusp.StripNorm

theorem select_costs {d N : ℕ} {Lh c c₀ cM D₀ G M H radius : ℝ}
    (hL : 0 ≤ Lh) (hN : 6/5 * Weights.s₀ d + Lh/(2*c) + 1 < 3/20 * N)
    (hc : 0 < c) (h₀ : 0 < c₀) (hm : 0 < cM) (hD : 0 ≤ D₀) (hG : 0 < G)
    (hM : 0 ≤ M) (hH : 1 ≤ H) (hr : 0 < radius) (A₀ : ℝ) :
    ∃ ζ ν δ : ℝ, 0 < ζ ∧ 1 ≤ ν ∧ 0 < δ ∧ δ < radius ∧ (2*ν*δ)^2 * M * H^2 ≤ 1/4 ∧
      ∀ {A B R K : ℝ}, 0 ≤ A → 0 ≤ B → 0 < R → 0 ≤ K →
      ∃ εmax : ℝ, 0 < εmax ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ εmax →
        ε^2 < 1 ∧ ∃ k : Costs d N c R ε K, k.L = Lh ∧ k.c₀ = c₀ ∧ k.cM = cM ∧
          k.D₀ = D₀ ∧ k.A₀ = A₀ ∧ k.G = G ∧ k.ν = ν ∧ k.δ = δ ∧
          k.A = A ∧ k.B = B ∧ k.ζ = ζ := by
  obtain ⟨ζ,ν,δ,h,hδ,hs⟩ := select_central h₀ hm hD hM hH hr A₀ G
  refine ⟨ζ,ν,δ,h.zeta_pos,h.nu_large,h.width_pos,hδ,hs,?_⟩
  intro A B R K hA hB hR hK
  obtain ⟨εmax,hpos,ht⟩ := entrance_tolerance hA hB h.zeta_pos hR hK hc
  refine ⟨εmax,hpos,?_⟩
  intro ε hε he
  obtain ⟨hu,hsmall⟩ := ht ε hε he
  let k : Costs d N c R ε K :=
    ⟨Lh,c₀,cM,D₀,Real.sqrt M * H,radius / 2,A₀,G,ζ,ν,δ,A,B,h,h₀,hL,hA,hB,hG,hN,hsmall⟩
  exact ⟨hu,k,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Cusp.StripNorm
