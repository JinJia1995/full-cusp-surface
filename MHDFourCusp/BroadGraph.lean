import MHDFourCusp.PlaneRoof
import MHDFourCusp.GraphDomain
import MHDFourCusp.Order

/-!
# A graph with four broad plateaus

The plateau width in scaled coordinates is chosen before the amplitude.
We work first with the continuous extensions of the scaled predictions
at zero amplitude. This removes all divisions by the amplitude from the
strict inequalities.
-/

set_option autoImplicit false
namespace MHDFourCusp.PlaneRoof
open Cusp Cusp.Cartesian Cusp.FullAtlas
open Filter Set
open scoped Topology ContDiff
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι] {T X : ι → ℝ}
  {b L r ε : ℝ} {R : ℝ → ℝ}

omit [Fintype ι] [Nonempty ι] in
theorem Graph.rescale (h : Graph T X b L r R) (he : 0 < ε) :
    Graph (fun i => T i / ε) (fun i => X i / ε) (b/ε) (L/ε) (r/ε)
      (fun x => R (ε * x) / ε) := by
  refine ⟨(h.smooth.comp (contDiff_const.mul contDiff_id)).div_const ε, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨div_le_div_of_nonneg_right (h.bounds _).1 he.le,
      div_le_div_of_nonneg_right (h.bounds _).2 he.le⟩
  · intro z w
    rw [← sub_div, div_le_iff₀ he]
    have k := h.slope (ε*z) (ε*w)
    rw [← mul_sub, abs_mul, abs_of_pos he] at k
    linarith only [k]
  · intro i z hz
    apply congrArg (· / ε)
    apply h.plateau
    have hi := (le_div_iff₀ he).mp hz
    rw [← abs_of_pos he, ← abs_mul] at hi
    rwa [abs_of_pos he, sub_mul, div_mul_cancel₀ _ he.ne', mul_comm z] at hi
  · obtain ⟨D,hD⟩ := h.tail
    refine ⟨D/ε, fun z hz => ?_⟩
    apply congrArg (· / ε)
    apply hD
    rw [abs_mul, abs_of_pos he, mul_comm]
    exact (div_le_iff₀ he).mp hz

omit [Fintype ι] [Nonempty ι] in
/-- The Lipschitz estimate on the line is an estimate in the full
space with its maximum norm. -/
theorem Graph.admissible (h : Graph T X b L r R) (hb : 0 < b) :
    Cauchy.Admissible (fun x _ => R x) := by
  refine ⟨fun x _ => hb.trans_le (h.bounds x).1, ?_, ?_⟩
  · intro i p
    simp [Cauchy.top, Cauchy.shift, longitudinal, e, Pi.single_apply]
  · intro p q
    have hu : |longitudinal 2 p - longitudinal 2 q| ≤ dist p q := by
      rw [dist_eq_norm]
      simpa [Real.norm_eq_abs, longitudinal] using norm_le_pi_norm (p-q) (some 0)
    refine (h.slope (longitudinal 2 p) (longitudinal 2 q)).trans ?_
    exact mul_le_mul (by norm_num) hu (abs_nonneg _) (by norm_num)

theorem robust {T' X' : ℝ → ι → ℝ}
    (ht : ∀ i, Tendsto (fun e => T' e i) (𝓝[>] 0) (𝓝 (T i)))
    (hx : ∀ i, Tendsto (fun e => X' e i) (𝓝[>] 0) (𝓝 (X i)))
    (sep : Separated T X) (hb : ∀ i, b < T i) (hl : ∀ i, T i < L) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∃ R, Graph (T' ε) (X' ε) b L r R := by
  obtain ⟨s,hs,gap⟩ := radius sep
  have A : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, T' ε i ∈ Ioo b L :=
    eventually_all.mpr (fun i => (ht i).eventually (Ioo_mem_nhds (hb i) (hl i)))
  have B : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j →
      2 * |T' ε i - T' ε j| + 2*s < |X' ε i - X' ε j| := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have h₁ := (tendsto_const_nhds (x := (2:ℝ))).mul ((ht i).sub (ht j)).abs
    have h₂ := ((hx i).sub (hx j)).abs
    exact (Tendsto.eventually_lt (h₁.add tendsto_const_nhds)
      h₂ (gap i j hij)).mono (fun _ h _ => h)
  refine ⟨s/2, by positivity, ?_⟩
  filter_upwards [A,B] with ε hA hB
  exact smooth_graph hs hB (fun i => (hA i).1.le) (fun i => (hA i).2.le)

open Family

theorem explicit_margin : Separated Family.τ Family.location :=
  fun _ _ hij => Family.separated hij

theorem lower_time (i : Family) : rightFast.τ / 2 < i.τ := by
  have h := rightFast.τ_pos
  obtain ⟨h₁,h₂,h₃⟩ := time_order
  cases i <;> linarith

theorem upper_time (i : Family) : i.τ < 2 * leftFast.τ := by
  have h := leftFast.τ_pos
  obtain ⟨h₁,h₂,h₃⟩ := time_order
  cases i <;> linarith

/-- A plateau of width comparable to 1/ε is available at each corrected
prediction. The height offset δ is fixed before choosing ε. -/
theorem corrected_graph (σ ξ : Family → ℝ) (δ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ R : ℝ → ℝ,
      Graph (fun i : Family => i.τ/ε + σ i - δ)
        (fun i : Family => i.c * (i.τ/ε + σ i) + ξ i)
        (rightFast.τ / 2 / ε) (2 * leftFast.τ / ε) (r/ε) R ∧
      Cauchy.Admissible (fun x _ => R x) := by
  letI : Nonempty Family := ⟨leftFast⟩
  let T' (ε : ℝ) (i : Family) := i.τ + ε * (σ i - δ)
  let X' (ε : ℝ) (i : Family) := i.location + ε * (i.c * σ i + ξ i)
  have ht (i : Family) : Tendsto (fun ε => T' ε i) (𝓝[>] 0) (𝓝 i.τ) := by
    have h : Continuous (fun ε => T' ε i) := continuous_const.add (continuous_id.mul continuous_const)
    simpa [T'] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hx (i : Family) : Tendsto (fun ε => X' ε i) (𝓝[>] 0) (𝓝 i.location) := by
    have h : Continuous (fun ε => X' ε i) := continuous_const.add (continuous_id.mul continuous_const)
    simpa [X'] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨r,hr,h⟩ := robust ht hx explicit_margin lower_time upper_time
  refine ⟨r,hr,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with ε hε he
  change 0 < ε at he
  obtain ⟨R, hR⟩ := hε
  have k := hR.rescale he
  have a : (fun i => T' ε i/ε) = fun i => i.τ/ε + σ i - δ := by
    ext i
    simp only [T', add_div, mul_div_cancel_left₀ _ he.ne']
    ring
  have b : (fun i => X' ε i/ε) = fun i => i.c * (i.τ/ε + σ i) + ξ i := by
    ext i
    simp only [X', add_div, mul_div_cancel_left₀ _ he.ne', location]
    ring
  rw [a,b] at k
  exact ⟨_,k,k.admissible (div_pos (half_pos rightFast.τ_pos) he)⟩

end
end MHDFourCusp.PlaneRoof
