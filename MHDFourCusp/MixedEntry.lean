import MHDFourCusp.MixedUniform
import MHDFourCusp.EntryTheorem

/-!
# The label derivatives at the entry section

On the short interval the physical derivative estimates apply to all
four families. We can therefore use the preceding mixed calculation
with p=1, without any separation assumption. At time zero the label
is the physical position, so that the label derivatives of v are the
spatial derivatives of the physical wave. The same argument applied
to J gives zero in every positive label order.
-/
set_option autoImplicit false

namespace MHDFourCusp.Mixed
open Set Filter Topology MHD MHD.PlaneEquations
open PlaneFlow (Below)
open PlaneRays (Background X α event)
open Wall (spatial w mhd)
open scoped ContDiff
noncomputable section

variable {U : Field} {K : Set State} {T : ℝ → ℝ} {b τ ε C M : ℝ}
variable {N : ℕ} {z : Point}

/-- Differentiation in the label depends only on the spatial trace.
No equality of these functions away from time zero is needed. -/
theorem initial_eq {f g : Scalar}
    (hf : ∀ a, Commuted.Smooth f (0,a)) (hg : ∀ a, Commuted.Smooth g (0,a))
    (he : ∀ a, f (0,a) = g (0,a)) (k : ℕ) (a : ℝ) :
    label k f (0,a) = label k g (0,a) := by
  induction k generalizing f g with
  | zero => exact he a
  | succ k ih =>
    rw [label_succ,label_succ]
    refine ih (fun x => Commuted.D_smooth _ (hf x)) (fun x => Commuted.D_smooth _ (hg x)) ?_
    intro x
    have hd := (hasDerivAt_const (𝕜 := ℝ) x (0:ℝ)).prodMk (hasDerivAt_id' x)
    have h₁ : HasDerivAt (fun y => f (0,y)) (Commuted.L f (0,x)) x :=
      ((hf x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hd
    have h₂ : HasDerivAt (fun y => g (0,y)) (Commuted.L g (0,x)) x :=
      ((hg x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x hd
    have eq : (fun y => f (0,y)) = fun y => g (0,y) := funext he
    rw [eq] at h₁
    exact h₁.unique h₂

theorem wave_label (i : Family) (U : Field) (k : ℕ) :
    label k (w mhd i U) = spatial mhd i k U := by
  induction k with
  | zero => rfl
  | succ k ih => rw [label_succ',ih]; rfl

theorem at_zero (h : Entry.Window T K U b N τ M C ε) (i : Family) (a : ℝ) :
    LabelEntry N (max 1 (2*M)) ε (amplitude i U (X U i)) (Interaction.spacing (X U i)) 0 a := by
  have h₀ (x) := h.bg.initial i (h.data.positive x)
  have hx (x) : ContDiffAt ℝ ∞ (X U i) (0,x) := by
    have ht := ((h.bg.velocity i).travel (h.data.below x)).smooth
    change ContDiffAt ℝ ∞ (X U i) (0,α U i (0,x)) at ht
    rwa [(h₀ x).2.1] at ht
  have hj (x) : Commuted.Smooth (Interaction.spacing (X U i)) (0,x) :=
    Commuted.D_smooth (0,1) (hx x)
  have hw (x) := Wall.smooth_w mhd i (Entry.regular h.bg (h.data.below x))
  have hv (x) : Commuted.Smooth (amplitude i U (X U i)) (0,x) := by
    have hb : ContDiffAt ℝ ∞ (w mhd i U) (Interaction.graph (X U i) (0,x)) := by
      rw [Interaction.graph,(h₀ x).1]
      exact hw x
    exact (hj x).mul (hb.comp _ (contDiffAt_fst.prodMk (hx x)))
  constructor
  · intro k hk
    have he (x) : amplitude i U (X U i) (0,x) = w mhd i U (0,x) := by
      rw [amplitude,(h₀ x).2.2,one_mul,Interaction.graph,(h₀ x).1]
      rfl
    rw [initial_eq hv hw he,wave_label]
    exact (h.all (h.data.below a) h.time.le i k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h.pos.le)
  · intro k _
    rw [initial_eq hj (g := fun _ => 1) (fun _ => contDiffAt_const) (fun x => (h₀ x).2.2)]
    cases k with
    | zero => simp
    | succ k =>
      have hz (k : ℕ) : label k (fun _ => 0) = fun _ => 0 := by
        induction k with
        | zero => rfl
        | succ k ih => rw [label_succ',ih]; funext; simp [Commuted.L,Commuted.D]
      have hd : Commuted.L (fun _ => 1) = fun _ => 0 := by
        funext; simp [Commuted.L,Commuted.D]
      rw [label_succ,hd,hz,abs_zero]
      exact zero_le_one.trans (le_max_left _ _)

def shortCost (M C τ : ℝ) :=
  max (1+4*C*M*τ) (max ((1+4*C*M*τ)*(2*M)) (C*(2*M)))

theorem short_prior (h : Entry.Window T K U b N τ M C ε)
    (hz : Below T z) (ht : z.1 ≤ τ) (i : Family) :
    WeakEstimate.RawStrip i U (X U i) (Bootstrap.q (α U) i z) N 1 (shortCost M C τ) ε := by
  let J := Bootstrap.J (X U) (α U) i z
  have hC := h.costs.pos
  have hM := h.init.pos
  have hτ := h.time
  have hJ : |J| ≤ 1+4*C*M*τ := by
    have he := (h.spacing hz ht i).trans (mul_le_of_le_one_right (by positivity) h.small)
    have he' := abs_sub_le J 1 0
    rw [sub_zero,sub_zero,abs_one] at he'
    exact he'.trans ((add_le_add he le_rfl).trans_eq (add_comm _ _))
  have hb : |w mhd i U z| ≤ 2*M*ε := h.all hz ht i 0 (Nat.zero_le _)
  have hg : Interaction.graph (X U i) (Bootstrap.q (α U) i z) = z := h.bg.event_end i hz
  refine ⟨hJ.trans (le_max_left _ _),?_,?_⟩
  · rw [amplitude,hg,abs_mul]
    exact (mul_le_mul hJ hb (abs_nonneg _) (by positivity)).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h.pos.le)
  · intro j hj k hk
    have hb' := h.costs.weak _ _ (Entry.regular h.bg hz) (h.bg.states _ hz) _ h.rpos h.unit
      (h.all hz ht) i _ h.rpos (fun l _ d hd => h.all hz ht l d hd) j hj k hk
    rw [Wall.chart_identity (Entry.chart h.bg hz i),hg,pow_one]
    exact hb'.2.trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h.pos.le)


/-- On the initial interval the scale for foreign waves is ε. At this
stage the four characteristic strips are allowed to overlap. -/
theorem short (N : ℕ) (hc : IsCompact K) (ho : K ⊆ oblique) (ht : 0 < τ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U b, Background T U b K →
      Entry.Datum T U ε → ∀ z, Below T z → z.1 ≤ τ → ∀ i,
        Bounds i U (X U i) (Bootstrap.q (α U) i z) N 1 D ε := by
  obtain ⟨M,hM⟩ := Entry.initial N
  obtain ⟨C,hC⟩ := Entry.costs N hc ho
  have hm := hM.pos
  have hc' := hC.pos
  obtain ⟨D,hd,h⟩ := along N hc ho (B := shortCost M C τ) (I := max 1 (2*M))
    (by unfold shortCost; positivity) (by positivity) ht.le
  refine ⟨D,hd,?_⟩
  filter_upwards [Entry.small_window hM hC ht] with ε hw T U b bg data z hz hτ i
  have win := hw T U b bg data
  have hl : z.1-0 ≤ τ/ε := by
    rw [sub_zero,le_div_iff₀ win.pos]
    exact (mul_le_of_le_one_right hz.1 win.small).trans hτ
  exact h i T b U K z 1 ε 0 bg hz le_rfl hz.1 hl le_rfl win.pos win.small
    (fun y hy => bg.states _ (bg.event_below i hz hy))
    (fun y hy => short_prior win (bg.event_below i hz hy) (hy.2.trans hτ) i)
    (at_zero win i _)

/-- Entry into the long interval requires only the two pure label
bounds. They follow from the preceding short-time estimate, even when
the upper graph does not cover the whole slice at time τ. -/
theorem label_entry (N : ℕ) (hc : IsCompact K) (ho : K ⊆ oblique) (ht : 0 < τ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U b, Background T U b K →
      Entry.Datum T U ε → ∀ z, Below T z → τ ≤ z.1 → ∀ i,
        LabelEntry N D ε (amplitude i U (X U i)) (Interaction.spacing (X U i)) τ
          (α U i z) := by
  obtain ⟨D,hd,hs⟩ := short N hc ho ht
  refine ⟨D,hd,?_⟩
  filter_upwards [hs] with ε h T U b bg data z hz hτ i
  have he : τ ∈ Icc 0 z.1 := ⟨ht.le,hτ⟩
  have hb := (h T U b bg data _ (bg.event_below i hz he) le_rfl i).next
  have eq : Bootstrap.q (α U) i (event U i z τ) = (τ,α U i z) :=
    Prod.ext rfl (bg.own_label i hz he)
  rw [eq] at hb
  exact hb

end
end MHDFourCusp.Mixed
