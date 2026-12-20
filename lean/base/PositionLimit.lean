import LevelFamily
import PlaneCell
import LevelBlowup
import TraceLimit
import BranchInverse
import PlaneLift

/-!
# The limiting position of the physical graphs

On overlapping time intervals the scalar inverse is unique along each
common fiber. Thus a time increment can be computed with just one smooth
extension. We subtract the plane motion before taking this increment.
The time derivative of the difference is in the low envelope, so the
error in passing to the limit is at most δ times the remaining time.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain FromGraph Normal SimpleWave Strip Weights
open scoped Topology ContDiff
noncomputable section

variable {ι : Type} {E κ D : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {ψ : D → ℝ}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {t₀ T Tmax R δ : ℝ} {n : ℕ} {lo up : Point n}

/-- Read the empty word and the one-letter time word in the position component. -/
theorem GraphInterval.position_low (ax : Axes e t a y θ l lo up R)
    (g : GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax)
    (hψ : ContDiff ℝ ∞ ψ) {s : ℝ} (hlo : g.low (n+1) ψ s ≤ δ) (z : Icc lo up) :
    |g.φ (ax.point s z) - ψ (ax.point s z)| ≤ δ ∧
    |mixed e [t] (g.φ-ψ) (ax.point s z)| ≤ δ := by
  letI := ax.nonempty
  have h := g.initial z
  have hf : ContDiff ℝ ∞ (g.q-r) := h.graph.sub h.ref
  have hp : ContDiff ℝ ∞ (g.φ-ψ) := h.position.sub hψ
  have bound := (envelope_le (n+1) e (join_smooth hf hp) ax.continuous).mp hlo
  have hn : ([] : List κ).length < 7 * sob (n+1) := by
    simp only [List.length_nil,sob]
    omega
  have ht : [t].length < 7 * sob (n+1) := by
    simp only [List.length_cons,List.length_nil,sob]
    omega
  have hd := bound [t] ht z
  rw [join_mixed e [t] hf hp] at hd
  constructor
  · rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans (bound [] hn z)
  · rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans hd

/-- Fix the label and compare two times on a single graph. -/
theorem GraphInterval.position_modulus (ax : Axes e t a y θ l lo up R)
    (g : GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax)
    (hψ : ContDiff ℝ ∞ ψ) {u v : ℝ} (hu : u ∈ Icc t₀ v)
    (low : ∀ s ∈ Icc t₀ v, g.low (n+1) ψ s ≤ δ) (z : Icc lo up) :
    ‖(g.φ (ax.point v z) - ψ (ax.point v z)) -
      (g.φ (ax.point u z) - ψ (ax.point u z))‖ ≤ δ * (v-u) := by
  rcases hu.2.eq_or_lt with he|hlt
  · simp [he]
  let F := fun s => (g.φ-ψ) (ax.point s z)
  let dF := fun s => mixed e [t] (g.φ-ψ) (ax.point s z)
  have hp : ContDiff ℝ ∞ (g.φ-ψ) := (g.initial z).position.sub hψ
  have hd (s : ℝ) : HasDerivAt F (dF s) s :=
    ((contDiff_infty_iff_fderiv.mp hp).1 _).hasFDerivAt.comp_hasDerivAt s (ax.velocity z s)
  obtain ⟨s,hss,hstep⟩ := branch_secant (p := F) (dp := dF) (m := u) (M := v)
    (fun s _ => hd s) (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  change ‖F v - F u‖ ≤ _
  rw [Real.norm_eq_abs,hstep,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu.2)]
  exact mul_le_mul_of_nonneg_right
    (GraphInterval.position_low ax g hψ (low s ⟨hu.1.trans hss.1,hss.2⟩) z).2
    (sub_nonneg.mpr hu.2)

/-- The actual positions converge uniformly. Their deviations from the
plane motion converge at rate δ, with terminal deviation at most δ. -/
theorem Realizes.position_limit (ax : Axes e t a y θ l lo up R)
    {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ v}
    {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}
    (ok : ∀ v, Realizes (h v) (g v)) (same : SameFibers h) (hT : t₀ < T) (late : T < Tmax)
    {ξ speed : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hs : ContDiff ℝ ∞ speed)
    (low : ∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ),
      (g v).low (n+1) (planePosition l θ ξ speed) s ≤ δ) :
    let ψ := planePosition l θ ξ speed
    ∃ P : Icc lo up → ℝ, Continuous P ∧
      TendstoUniformly (fun v z => (g v).φ (ax.point v z)) P atTop ∧
      (∀ (v : Ico t₀ (min T Tmax)) (z : Icc lo up),
        |((g v).φ (ax.point v z) - ψ (ax.point v z)) - (P z - ψ (ax.point T z))| ≤
          δ * (T-v)) ∧
      ∀ z, |P z - ψ (ax.point T z)| ≤ δ := by
  intro ψ
  classical
  letI := ax.nonempty
  have hψ : ContDiff ℝ ∞ ψ := planePosition_smooth l θ hξ hs
  let F : ℝ → Icc lo up → ℝ := fun v =>
    if hv : v ∈ Ico t₀ (min T Tmax) then
      fun z => (g ⟨v,hv⟩).φ (ax.point v z) - ψ (ax.point v z)
    else 0
  have eq (v : Ico t₀ (min T Tmax)) (u : ℝ) (hu : u ∈ Icc t₀ (v : ℝ)) (z : Icc lo up) :
      F u z = (g v).φ (ax.point u z) - ψ (ax.point u z) := by
    have ht : u ∈ Ico t₀ (min T Tmax) := ⟨hu.1,hu.2.trans_lt v.property.2⟩
    dsimp only [F]
    rw [dif_pos ht]
    exact congrArg (fun w => w - ψ (ax.point u z))
      (Realizes.agree ok same v ⟨u,ht⟩ hu.2 z).1.symm
  have hm (v : ℝ) (hv : v ∈ Ico t₀ T) (u : ℝ) (hu : u ∈ Icc t₀ v) (z : Icc lo up) :
      ‖F v z - F u z‖ ≤ δ * (v-u) := by
    let q : Ico t₀ (min T Tmax) := ⟨v,hv.1,lt_min hv.2 (hv.2.trans late)⟩
    rw [eq q v ⟨hv.1,le_rfl⟩ z,eq q u hu z]
    exact GraphInterval.position_modulus ax (g q) hψ hu (low q) z
  obtain ⟨G,hG,bound⟩ := uniform_trace («ω» := fun s => δ*s) (F := F) hT
    (continuous_const.mul continuous_id) (mul_zero δ) hm
  have hx (s : ℝ) : Continuous (ax.point s) :=
    ax.continuous.comp (continuous_const.prodMk continuous_id)
  have hcont : Continuous G := by
    apply hG.continuous
    filter_upwards [Ico_mem_nhdsLT hT] with v hv
    let q : Ico t₀ (min T Tmax) := ⟨v,hv.1,lt_min hv.2 (hv.2.trans late)⟩
    rw [show F v = fun z => (g q).φ (ax.point v z) - ψ (ax.point v z) from
      funext (eq q v ⟨hv.1,le_rfl⟩)]
    have hp := ((g q).initial (Classical.arbitrary (Icc lo up))).position
    exact (hp.continuous.comp (hx v)).sub (hψ.continuous.comp (hx v))
  have val (z : Icc lo up) : |G z| ≤ δ := by
    apply le_of_tendsto (hG.tendsto_at z).abs
    filter_upwards [Ico_mem_nhdsLT hT] with v hv
    let q : Ico t₀ (min T Tmax) := ⟨v,hv.1,lt_min hv.2 (hv.2.trans late)⟩
    rw [eq q v ⟨hv.1,le_rfl⟩ z]
    exact (GraphInterval.position_low ax (g q) hψ (low q v ⟨hv.1,le_rfl⟩) z).1
  let P := fun z => G z + ψ (ax.point T z)
  have dif (z : Icc lo up) : P z - ψ (ax.point T z) = G z := add_sub_cancel_right _ _
  have err (v : Ico t₀ (min T Tmax)) (z : Icc lo up) :
      |G z - ((g v).φ (ax.point v z) - ψ (ax.point v z))| ≤ δ * (T-v) := by
    have he := bound v ⟨v.property.1,(lt_min_iff.mp v.property.2).1⟩ z
    rw [Real.norm_eq_abs,eq v v ⟨v.property.1,le_rfl⟩ z] at he
    exact he
  refine ⟨P,hcont.add (hψ.continuous.comp (hx T)),?_,?_,?_⟩
  · have hv : Continuous (fun z : Icc lo up => speed (z.val ax.k)) :=
      hs.continuous.comp ((continuous_apply ax.k).comp continuous_subtype_val)
    obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
    have plane (s : ℝ) (z : Icc lo up) :
        ψ (ax.point s z) = ξ (z.val ax.k) + s * speed (z.val ax.k) := by
      simp only [ψ,planePosition,(ax.at_point s z).1,(ax.at_point s z).2]
    have ht : Tendsto (fun v : Ico t₀ (min T Tmax) => (v : ℝ)) atTop (𝓝 T) :=
      (contact_approach hT late).mono_right nhdsWithin_le_nhds
    have near : Tendsto (fun v : Ico t₀ (min T Tmax) => (δ+B)*(T-v)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := T)).sub ht).const_mul (δ+B)
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [near.eventually (gt_mem_nhds hε)] with v hv'
    intro z
    have hvt : 0 ≤ T-v := sub_nonneg.mpr (lt_min_iff.mp v.property.2).1.le
    have bnd : |speed (z.val ax.k)| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB z (mem_univ _)
    have step : |ψ (ax.point T z) - ψ (ax.point v z)| ≤ B*(T-v) := by
      rw [plane,plane,add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_nonneg hvt,mul_comm]
      exact mul_le_mul_of_nonneg_right bnd hvt
    rw [Real.dist_eq,show P z - (g v).φ (ax.point v z) =
      (G z - ((g v).φ (ax.point v z) - ψ (ax.point v z))) +
        (ψ (ax.point T z) - ψ (ax.point v z)) by dsimp only [P]; ring]
    refine (abs_add_le _ _).trans_lt ((add_le_add (err v z) step).trans_lt ?_)
    rw [← add_mul]
    exact hv'
  · intro v z
    rw [dif,abs_sub_comm]
    exact err v z
  · intro z
    rw [dif]
    exact val z

end
end Cusp.StripNorm
