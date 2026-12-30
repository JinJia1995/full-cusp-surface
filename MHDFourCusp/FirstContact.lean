import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# First contact on a raised plateau

Only the central rectangle of labels is known to survive up to the top.
The continuation alternative concerns the entire added region. The
lower estimate forces all small spacings into the central rectangle.
This is the point where the errors of order ε² locate the time to
order ε and the initial label to the same order.
-/

set_option autoImplicit false
namespace MHDFourCusp.FirstContact
open Set Filter
open scoped Topology
noncomputable section

/-- The parameters concern a single family. Here t₀ denotes the corrected
prediction, a₀ the minimum of the leading compression and δ the height
of the lower face below the prediction. -/
structure Window where
  t₀ : ℝ
  a₀ : ℝ
  δ : ℝ
  r : ℝ
  ε : ℝ
  k : ℝ
  η : ℝ
  C : ℝ
  hr : 0 < r
  he : 0 < ε
  hk : 0 < k
  hη : 0 < η
  hc : 0 ≤ C
  short : C * ε < k * δ
  narrow : 2 * C * ε ^ 2 < η * r ^ 2

namespace Window
variable (w : Window)

def left := w.t₀ - w.δ
def band := Icc (w.a₀ - w.r) (w.a₀ + w.r)
def box (T : ℝ) := Icc w.left T ×ˢ w.band

theorem mem_band {a : ℝ} : a ∈ w.band ↔ |a - w.a₀| ≤ w.r := by
  rw [band, mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem center : w.a₀ ∈ w.band := w.mem_band.mpr (by rw [sub_self, abs_zero]; exact w.hr.le)

end Window

/-- A regular truncation can fail to continue strictly before the cap
only if no uniform positive lower bound on spacing survives there.
The set S can be much larger than the common label rectangle. -/
structure Truncation (w : Window) (T : ℝ) (S : Set (ℝ × ℝ)) (J : ℝ → ℝ → ℝ) : Prop where
  start : w.left < T
  times : ∀ p ∈ S, p.1 ∈ Ico w.left T
  common : Ico w.left T ×ˢ w.band ⊆ S
  positive : ∀ p ∈ S, 0 < J p.1 p.2
  upper : ∀ s ∈ Ico w.left T, J s w.a₀ ≤ -w.ε * w.k * (s - w.t₀) + w.C * w.ε^2
  lower : ∀ p ∈ S, w.η * (p.2 - w.a₀)^2 - w.ε * w.k * (p.1 - w.t₀)
    - w.C * w.ε^2 ≤ J p.1 p.2
  continuation : ∀ d : ℝ, 0 < d → (∀ p ∈ S, d ≤ J p.1 p.2) → w.t₀ + w.δ ≤ T
  closed : ContinuousOn (Function.uncurry J) (w.box T)

namespace Truncation
variable {w : Window} {T : ℝ} {S : Set (ℝ × ℝ)} {J : ℝ → ℝ → ℝ}
  (h : Truncation w T S J)
include h

theorem terminal_limit {a : ℝ} (ha : a ∈ w.band) :
    Tendsto (fun s => J s a) (𝓝[<] T) (𝓝 (J T a)) := by
  have vel : Tendsto (fun s : ℝ => (s,a)) (𝓝[<] T) (𝓝[w.box T] (T,a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (show Tendsto id (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds).prodMk_nhds
        tendsto_const_nhds
    · filter_upwards [Ioo_mem_nhdsLT h.start] with s hs
      exact ⟨Ioo_subset_Icc_self hs,ha⟩
  exact (h.closed (T,a) ⟨right_mem_Icc.mpr h.start.le, ha⟩).tendsto.comp vel

theorem terminal_nonneg {a : ℝ} (ha : a ∈ w.band) : 0 ≤ J T a := by
  apply ge_of_tendsto (h.terminal_limit ha)
  filter_upwards [Ioo_mem_nhdsLT h.start] with s hs
  exact (h.positive (s,a) (h.common ⟨Ioo_subset_Ico_self hs,ha⟩)).le

theorem time_upper : w.k * (T - w.t₀) ≤ w.C * w.ε := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have up : J T w.a₀ ≤ -w.ε * w.k * (T - w.t₀) + w.C * w.ε^2 := by
    refine le_of_tendsto_of_tendsto (h.terminal_limit w.center)
      ((tendsto_const_nhds.mul (ht.sub_const _)).add_const _) ?_
    filter_upwards [Ioo_mem_nhdsLT h.start] with s hs
    exact h.upper s (Ioo_subset_Ico_self hs)
  apply le_of_mul_le_mul_left _ w.he
  linarith [h.terminal_nonneg w.center]

theorem before_cap : T < w.t₀ + w.δ := by
  have := lt_of_mul_lt_mul_left (h.time_upper.trans_lt w.short) w.hk.le
  linarith

theorem terminal_lower {a : ℝ} (ha : a ∈ w.band) :
    w.η * (a - w.a₀)^2 - w.ε * w.k * (T - w.t₀) - w.C * w.ε^2 ≤ J T a := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (ht.sub_const _))).sub_const _)
    (h.terminal_limit ha) ?_
  filter_upwards [Ioo_mem_nhdsLT h.start] with s hs
  exact h.lower (s,a) (h.common ⟨Ioo_subset_Ico_self hs,ha⟩)

theorem exterior {p : ℝ × ℝ} (hp : p ∈ S) (ha : p.2 ∉ w.band) :
    w.η * w.r^2 - 2 * w.C * w.ε^2 ≤ J p.1 p.2 := by
  have h1 := (h.times p hp).2
  have h2 := (mul_le_mul_of_nonneg_left (sub_le_sub_right h1.le w.t₀) w.hk.le).trans h.time_upper
  have h3 := mul_le_mul_of_nonneg_left h2 w.he.le
  have h4 := sq_le_sq.mpr (show |w.r| ≤ |p.2 - w.a₀| by
    rw [abs_of_pos w.hr]; exact le_of_not_ge (mt (w.mem_band.mpr) ha))
  linarith [h.lower p hp, mul_le_mul_of_nonneg_left h4 w.hη.le]

/-- The first vanishing spacing is attained on the common top face. -/
theorem contact : ∃ a ∈ w.band, J T a = 0 := by
  have hc : IsCompact (w.box T) := isCompact_Icc.prod isCompact_Icc
  have hn : (w.box T).Nonempty := ⟨(T,w.a₀),right_mem_Icc.mpr h.start.le,w.center⟩
  obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn hn h.closed
  have hmin : J p.1 p.2 ≤ 0 := by
    by_contra! hpos
    let d := min (J p.1 p.2) (w.η * w.r^2 - 2 * w.C * w.ε^2)
    have hd : 0 < d := lt_min hpos (sub_pos.mpr w.narrow)
    apply (not_le.mpr h.before_cap) (h.continuation d hd ?_)
    intro q hq
    by_cases ha : q.2 ∈ w.band
    · exact (min_le_left _ _).trans (hm (show q ∈ w.box T from
        ⟨Ico_subset_Icc_self (h.times q hq),ha⟩))
    · exact (min_le_right _ _).trans (h.exterior hq ha)
  rcases hp.1.2.eq_or_lt with he | ht
  · rw [he] at hmin
    exact ⟨p.2,hp.2, le_antisymm hmin (h.terminal_nonneg hp.2)⟩
  · exact False.elim (hmin.not_lt (h.positive p (h.common ⟨⟨hp.1.1,ht⟩,hp.2⟩)))

theorem location {a : ℝ} (ha : a ∈ w.band) (hz : J T a = 0) :
    w.k * |T - w.t₀| ≤ w.C * w.ε ∧
    w.η * (a - w.a₀)^2 ≤ 2 * w.C * w.ε^2 := by
  have hp := h.terminal_lower ha
  constructor
  · rw [← abs_of_pos w.hk, ← abs_mul, abs_le]
    refine ⟨?_,h.time_upper⟩
    apply le_of_mul_le_mul_left _ w.he
    linarith [mul_nonneg w.hη.le (sq_nonneg (a-w.a₀))]
  · linarith [mul_le_mul_of_nonneg_left h.time_upper w.he.le]

theorem interior_zero {a : ℝ} (ha : a ∈ w.band) (hz : J T a = 0) :
    a ∈ Ioo (w.a₀ - w.r) (w.a₀ + w.r) := by
  have hs := lt_of_mul_lt_mul_left ((h.location ha hz).2.trans_lt w.narrow) w.hη.le
  rw [sq_lt_sq,abs_of_pos w.hr,abs_lt] at hs
  constructor <;> linarith [hs.1,hs.2]

theorem stationary {a : ℝ} (ha : a ∈ w.band) (hz : J T a = 0) :
    deriv (J T) a = 0 := by
  have hi := h.interior_zero ha hz
  have hm : IsLocalMin (J T) a := by
    filter_upwards [Icc_mem_nhds hi.1 hi.2] with b hb
    exact hz.le.trans (h.terminal_nonneg hb)
  exact hm.deriv_eq_zero

theorem unique (hcurv : ∀ a ∈ Ioo (w.a₀ - w.r) (w.a₀ + w.r), 0 < deriv (deriv (J T)) a) :
    ∃! a, a ∈ w.band ∧ J T a = 0 := by
  have hmono : StrictMonoOn (deriv (J T)) (Ioo (w.a₀ - w.r) (w.a₀ + w.r)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro a ha
      exact (differentiableAt_of_deriv_ne_zero (hcurv a ha).ne').continuousAt.continuousWithinAt
    · exact fun a ha => hcurv a (interior_subset ha)
  obtain ⟨a,ha,hz⟩ := h.contact
  refine ⟨a, ⟨ha,hz⟩, ?_⟩
  rintro b ⟨hb,he⟩
  exact hmono.injOn (h.interior_zero hb he) (h.interior_zero ha hz)
    ((h.stationary hb he).trans (h.stationary ha hz).symm)

end Truncation
end
end MHDFourCusp.FirstContact
