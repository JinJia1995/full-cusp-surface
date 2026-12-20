import GraphInterval

/-!
# Comparing the time derivatives of two spacings

The envelope includes the word consisting of one time derivative.
Its spacing component gives the error in the compression rate.
-/
namespace Cusp.StripNorm.GraphInterval
open Chain Frame Weights
open scoped ContDiff

variable {ι E κ D Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {U₀ : E} {t₀ Tmax : ℝ} {period : ι → D}
  {X : ℝ → Ω → D} [Fintype κ] [DecidableEq κ]
  [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  (g : GraphInterval e t a y b S X r l A U₀ period t₀ Tmax)

theorem compression {d : ℕ} {ψ : D → ℝ} {s c : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hX : Continuous (Function.uncurry X))
    (hlo : g.low d ψ s ≤ c/50)
    (hplane : ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50) :
    ∀ z, c ≤ -graphRate e t g.q X s z ∧ -graphRate e t g.q X s z ≤ (1+1/20)*c := by
  intro z
  have h := g.initial z
  have hn : [t].length < 7 * sob d := by
    unfold sob
    simp only [List.length_cons,List.length_nil]
    omega
  have hf : ContDiff ℝ ∞ (g.q-r) := h.graph.sub h.ref
  have hp : ContDiff ℝ ∞ (g.φ-ψ) := h.position.sub hψ
  have hu := (envelope_le d e (join_smooth hf hp) hX).mp hlo [t] hn z
  rw [join_mixed e [t] hf hp, mixed_sub e [t] h.graph h.ref, Pi.sub_apply] at hu
  let v := mixed e [t] g.q (X s z) - mixed e [t] r (X s z)
  have hv : ‖v‖ ≤ c/50 := (norm_fst_le _).trans hu
  have herr : |graphRate e t g.q X s z - (mixed e [t] r (X s z)).2.1.1| ≤ c/50 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv))
  obtain ⟨h₁,h₂⟩ := hplane z
  obtain ⟨h₃,h₄⟩ := abs_le.mp herr
  constructor
  · linarith only [h₁,h₄]
  · linarith only [h₂,h₃]

end Cusp.StripNorm.GraphInterval
