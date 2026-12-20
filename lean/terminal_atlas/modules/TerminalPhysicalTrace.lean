import TerminalCubicInverse
import Mathlib.Topology.Order.IntermediateValue

namespace Cusp.TerminalUpgrade

open Set Filter
open scoped Topology

/-- Fix the physical longitudinal position. The inverse labels at earlier
times converge even when the derivative of the terminal position vanishes. -/
theorem inverse_label_limit {β : Type*} {L : Filter β} {l r a x : ℝ}
    (hla : l < a) (har : a < r) {Φ : β → ℝ → ℝ} {P : ℝ → ℝ}
    (monoP : StrictMonoOn P (Icc l r)) (hx : P a = x)
    (limP : TendstoUniformlyOn Φ P L (Icc l r))
    {inv : β → ℝ} (hinv : ∀ᶠ i in L, inv i ∈ Icc l r ∧ Φ i (inv i) = x) :
    Tendsto inv L (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := min (ε/2) (min ((a-l)/2) ((r-a)/2))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have hdl : d ≤ (a-l)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdr : d ≤ (r-a)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hlo : a-d ∈ Icc l r := ⟨by linarith,by linarith⟩
  have hhi : a+d ∈ Icc l r := ⟨by linarith,by linarith⟩
  have ha : a ∈ Icc l r := ⟨hla.le,har.le⟩
  have left : P (a-d) < x := (monoP hlo ha (by linarith)).trans_eq hx
  have right : x < P (a+d) := hx ▸ monoP ha hhi (by linarith)
  let ρ := min (x-P (a-d)) (P (a+d)-x)
  have hρ : 0 < ρ := lt_min (sub_pos.mpr left) (sub_pos.mpr right)
  filter_upwards [hinv, Metric.tendstoUniformlyOn_iff.mp limP ρ hρ] with i hi near
  have hs : |P (inv i)-x| < ρ := by
    simpa only [Real.dist_eq,hi.2] using near (inv i) hi.1
  have plow : P (a-d) < P (inv i) := by
    linarith only [(abs_lt.mp hs).1,min_le_left (x-P (a-d)) (P (a+d)-x)]
  have pup : P (inv i) < P (a+d) := by
    linarith only [(abs_lt.mp hs).2,min_le_right (x-P (a-d)) (P (a+d)-x)]
  have alow := (monoP.lt_iff_lt hlo hi.1).mp plow
  have aup := (monoP.lt_iff_lt hi.1 hhi).mp pup
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [alow,aup,hdε]

/-- The left limit is a true physical trace, not a use of the unspecified
value of the original solution at its lifespan endpoint. -/
theorem state_trace_at_fixed_position {β E : Type*} [NormedAddCommGroup E]
    {L : Filter β} {l r a x : ℝ}
    (hla : l < a) (har : a < r) {Φ : β → ℝ → ℝ} {P : ℝ → ℝ}
    (monoP : StrictMonoOn P (Icc l r)) (xa : P a = x)
    (limP : TendstoUniformlyOn Φ P L (Icc l r))
    {U : β → ℝ → E} {U₀ : ℝ → E}
    (limU : TendstoUniformlyOn U U₀ L (Icc l r))
    (contU : ContinuousOn U₀ (Icc l r))
    {V : β → ℝ → E}
    (hmono : ∀ᶠ i in L, MonotoneOn (Φ i) (Icc l r))
    (hcont : ∀ᶠ i in L, ContinuousOn (Φ i) (Icc l r))
    (pullback : ∀ᶠ i in L, ∀ b ∈ Icc l r, V i (Φ i b) = U i b) :
    Tendsto (fun i => V i x) L (𝓝 (U₀ a)) := by
  classical
  have ha : a ∈ Icc l r := ⟨hla.le,har.le⟩
  have hlr := hla.le.trans har.le
  have lower : P l < x := (monoP ⟨le_rfl,hlr⟩ ha hla).trans_eq xa
  have upper : x < P r := xa ▸ monoP ha ⟨hlr,le_rfl⟩ har
  have atleft := (limP.tendsto_at (show l ∈ Icc l r from ⟨le_rfl,hlr⟩)).eventually (Iio_mem_nhds lower)
  have atright := (limP.tendsto_at (show r ∈ Icc l r from ⟨hlr,le_rfl⟩)).eventually (Ioi_mem_nhds upper)
  have exist : ∀ᶠ i in L, ∃ b, b ∈ Icc l r ∧ Φ i b = x := by
    filter_upwards [atleft,atright,hcont] with i il ir ic
    exact intermediate_value_Icc hlr ic ⟨il.le,ir.le⟩
  let inv (i : β) : ℝ := if h : ∃ b, b ∈ Icc l r ∧ Φ i b = x then h.choose else a
  have invSpec : ∀ᶠ i in L, inv i ∈ Icc l r ∧ Φ i (inv i) = x := by
    filter_upwards [exist] with i hi
    simpa only [inv,dif_pos hi] using hi.choose_spec
  have hinv := inverse_label_limit hla har monoP xa limP invSpec
  have inside : Tendsto inv L (𝓝[Icc l r] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hinv,invSpec.mono fun _ h => h.1⟩
  have hmove := limU.tendsto_comp (contU a ha) inside
  have eq : ∀ᶠ i in L, U i (inv i) = V i x := by
    filter_upwards [invSpec,pullback,hmono] with i hi hp _
    rw [← hp _ hi.1,hi.2]
  exact hmove.congr' eq

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.inverse_label_limit
#print axioms Cusp.TerminalUpgrade.state_trace_at_fixed_position
