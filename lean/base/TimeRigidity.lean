import LocalStability
import PathLimit

/-!
# Agreement of limits on the common lifespan

Interleave two subsequences of approximations. Every fixed time below
the shorter lifespan eventually precedes both terminal times. The
interleaved data are still Cauchy because their indices tend to infinity.
Local stability therefore gives one limiting field on the common time
interval. Its even and odd subsequences identify the two limits.
-/
namespace Cusp.StripNorm
open Set Filter SimpleWave Strip MeasureTheory
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}
  {aux : Reg.Region e t (Axes.origin e t) ax.L E k N L}
  {m : Measure (ℝ × Icc lo up)} {base data : D → E} {Ω H : Set E}
  {c : ℝ} {Tᵢ : ℕ → ℝ} {W fᵢ : ℕ → D → E}
  [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 1600000 in
theorem Approximation.same_limit (app : Approximation ax aux m base H c Tᵢ fᵢ W)
    (stable : LocalStability ax aux m base Ω) (compact : IsCompact H) (safe : H ⊆ Ω)
    (hc : 0 < c) (smooth : ∀ i, ContDiff ℝ ∞ (fᵢ i)) (initial : SliceCauchy ax m fᵢ 0)
    (trace : ∀ x, θ x = 0 → Tendsto (fun i => fᵢ i x) atTop (𝓝 (data x)))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ) {T S : ℝ} (hT : 0 < T)
    (times : Tendsto (Tᵢ ∘ φ) atTop (𝓝 T)) (times' : Tendsto (Tᵢ ∘ ψ) atTop (𝓝 S))
    (le : T ≤ S) :
    ∀ x, θ x ∈ Ico 0 T → limitField (W ∘ φ) x = limitField (W ∘ ψ) x := by
  let σ : ℕ → ℕ := fun k => if k%2 = 0 then φ (k/2) else ψ (k/2)
  have cofinal : Tendsto σ atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (2*a)] with k hk
    have large : a ≤ k/2 := by omega
    unfold σ
    split
    · exact large.trans (hφ.id_le _)
    · exact large.trans (hψ.id_le _)
  have cauchy : SliceCauchy ax m (fᵢ ∘ σ) 0 := by
    intro ε he
    obtain ⟨n,tail⟩ := initial ε he
    obtain ⟨k,hk⟩ := eventually_atTop.mp (cofinal.eventually (eventually_ge_atTop n))
    exact ⟨k,fun i hi j hj => tail (σ i) (hk i hi) (σ j) (hk j hj)⟩
  have valid (r : ℝ) (hr : r < T) : ∀ᶠ i in atTop, r < (Tᵢ ∘ σ) i := by
    have pair := (times.eventually (lt_mem_nhds hr)).and
      (times'.eventually (lt_mem_nhds (hr.trans_le le)))
    obtain ⟨j,hj⟩ := eventually_atTop.mp pair
    filter_upwards [eventually_ge_atTop (2*j)] with i hi
    have both := hj (i/2) (by omega)
    simp only [Function.comp_apply,σ]
    split
    · exact both.1
    · exact both.2
  have common := (app.comp σ).prefix_solution stable compact safe hc hT valid
    (fun i => smooth (σ i)) cauchy (fun x hx => (trace x hx).comp cofinal)
  have even (i : ℕ) : σ (2*i) = φ i := by
    simp only [σ,if_pos (show 2*i%2 = 0 by omega),show 2*i/2 = i by omega]
  have odd (i : ℕ) : σ (2*i+1) = ψ i := by
    simp only [σ,if_neg (show ¬ (2*i+1)%2 = 0 by omega),show (2*i+1)/2 = i by omega]
  have growEven : Tendsto (fun i : ℕ => 2*i) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with i hi
    omega
  have growOdd : Tendsto (fun i : ℕ => 2*i+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with i hi
    omega
  intro x hx
  have values := common.values x hx
  have first : Tendsto (fun i => (W ∘ φ) i x) atTop (𝓝 (limitField (W ∘ σ) x)) := by
    exact (values.comp growEven).congr'
      (Eventually.of_forall fun i => congrArg (fun j => W j x) (even i))
  have second : Tendsto (fun i => (W ∘ ψ) i x) atTop (𝓝 (limitField (W ∘ σ) x)) := by
    exact (values.comp growOdd).congr'
      (Eventually.of_forall fun i => congrArg (fun j => W j x) (odd i))
  exact first.limUnder_eq.trans second.limUnder_eq.symm

end Cusp.StripNorm
