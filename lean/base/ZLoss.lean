import Frame
import Embedding
import Words

/-!
# One more transverse derivative of the state column

The word α acts on the perturbation, and the coefficient fields are
evaluated on the actual graph. The product rule adds a final letter j
to the word and produces a coefficient term at order α. We estimate
both directly from the state and slope components. The argument works
at length N - 1 without any input of order N + 1.
-/

namespace Cusp.ZLoss

open MeasureTheory Slice Chain Column Frame
open scoped ContDiff
noncomputable section

variable {ι κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extract the commuted data from a derivative of the full graph tuple. -/
def data (p : Q ι E) : Data ι E := ⟨p.2.1.1, p.2.1.2, p.2.2.1, p.2.2.2⟩

/-- Only the three coefficient fields occurring in the definition of Z
are differentiated. -/
def change (e : κ → D) (j : κ) (c : D → Coeff ι E) (x : D) : Change ι E where
  M := directional e j (fun z => (c z).M) x
  C i := directional e j (fun z => (c z).C i) x
  V := directional e j (fun z => (c z).V) x

structure Regular (c : D → Coeff ι E) (x : D) : Prop where
  M : ContDiffAt ℝ 1 (fun z => (c z).M) x
  C : ∀ i, ContDiffAt ℝ 1 (fun z => (c z).C i) x
  V : ContDiffAt ℝ 1 (fun z => (c z).V) x

variable [Fintype ι]

def Z (e : κ → D) (α : List κ) (c : D → Coeff ι E) (u : D → Q ι E) (x : D) : E :=
  (c x).Z (data (mixed e α u x))

section Derivative

variable {c : D → Coeff ι E} {u : D → Q ι E} {x : D}

/-- Continuity of the actual derivative will allow us to integrate
its squared norm directly. -/
theorem Regular.column (hc : Regular c x) (e : κ → D) (α : List κ)
    (hu : ContDiff ℝ ∞ u) : ContDiffAt ℝ 1 (Z e α c u) x := by
  have hd : ContDiffAt ℝ 1 (mixed e α u) x :=
    (Embedding.mixed_smooth e α hu).contDiffAt.of_le (by simp)
  have hw (i : ι) := contDiffAt_pi.mp hd.snd.snd.snd i
  have hk (i : ι) := contDiffAt_pi.mp hd.snd.fst.snd i
  exact (hc.M.clm_apply hd.snd.snd.fst).add
    (ContDiffAt.sum fun i _ => (hc.C i).clm_apply ((hw i).sub ((hk i).smul hc.V)))

theorem Regular.continuous (hc : Regular c x) (e : κ → D) (j : κ) (α : List κ)
    (hu : ContDiff ℝ ∞ u) : ContinuousAt (directional e j (Z e α c u)) x :=
  (((hc.column e α hu).fderiv_right (m := 0) (by simp)).clm_apply
    (contDiffAt_const (c := e j))).continuousAt

/-- The transverse derivative is taken after the entire mixed word.
The product rule for wᵢ - kᵢ V accounts for the derivative of V in T. -/
theorem derivative (hc : Regular c x) (e : κ → D) (j : κ) (α : List κ)
    (hu : ContDiff ℝ ∞ u) :
    directional e j (Z e α c u) x = Z e (α ++ [j]) c u x +
      (c x).T (data (mixed e α u x)) (change e j c x) := by
  have hd := ((contDiff_infty_iff_fderiv.mp (Embedding.mixed_smooth e α hu)).1 x).hasFDerivAt
  have hm := (hc.M.differentiableAt le_rfl).hasFDerivAt.clm_apply hd.snd.snd.fst
  have hw (i : ι) := hasFDerivAt_pi'.mp hd.snd.snd.snd i
  have hk (i : ι) := hasFDerivAt_pi'.mp hd.snd.fst.snd i
  have hy (i : ι) := (hw i).sub ((hk i).smul (hc.V.differentiableAt le_rfl).hasFDerivAt)
  have hcy (i : ι) := ((hc.C i).differentiableAt le_rfl).hasFDerivAt.clm_apply (hy i)
  have hz := (hm.add (HasFDerivAt.sum (u := Finset.univ) (fun i _ => hcy i))).fderiv
  change fderiv ℝ (Z e α c u) x = _ at hz
  unfold directional
  rw [hz, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
  change _ = (c x).Z (data (mixed e (α ++ [j]) u x)) + _
  rw [← Coeff.dZ_restore, Embedding.mixed_append, Coeff.dZ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
  · exact add_comm _ _
  · intro i _
    exact add_comm _ _

end Derivative

variable {T Ω : Type*}

/-- Uniform bounds for the values and first derivatives on the slices.
The symbols only have to be C¹ at the indicated points. -/
structure Bounds (e : κ → D) (j : κ) (X : T → Ω → D)
    (c : T → D → Coeff ι E) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  regular : ∀ s z, Regular (c s) (X s z)
  M : ∀ s z, ‖(c s (X s z)).M‖ ≤ B
  C : ∀ i s z, ‖(c s (X s z)).C i‖ ≤ B
  V : ∀ s z, ‖(c s (X s z)).V‖ ≤ B
  dM : ∀ s z, ‖(change e j (c s) (X s z)).M‖ ≤ B
  dC : ∀ i s z, ‖(change e j (c s) (X s z)).C i‖ ≤ B
  dV : ∀ s z, ‖(change e j (c s) (X s z)).V‖ ≤ B

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [DecidableEq κ]

/-- Density J is kept for both inputs. The array norms are the finite
product norms on (V,W) and K. No estimate for Z or T is assumed. -/
structure Energy (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (e : κ → D) (t : κ)
    (X : T → Ω → D) (u : T → D → Q ι E) : Prop where
  state : ∀ β : List κ, β.length ≤ N →
    Control m P (Slice.weight P d β.length (β.count t))
      (fun s z => (mixed e β (u s) (X s z)).2.2)
  slope : ∀ β : List κ, β.length ≤ N →
    Control m P (Slice.weight P d β.length (β.count t))
      (fun s z => (mixed e β (u s) (X s z)).2.1.2)

variable {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t j : κ}
    {X : T → Ω → D} {u : T → D → Q ι E} {c : T → D → Coeff ι E}
    {B : ℝ} {α : List κ}

section Operations

variable {w : T → ℝ} {f g : T → Ω → E}

theorem apply_matrix (hf : Control m P w f) {A : T → Ω → E →L[ℝ] E}
    (hb : 0 ≤ B) (ha : ∀ s z, ‖A s z‖ ≤ B) :
    Control m P w (fun s z => A s z (f s z)) := by
  refine hf.scale hb ?_
  intro s z
  exact ((A s z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (ha s z) (norm_nonneg _))

theorem apply_scalar {k : T → Ω → ℝ} (hk : Control m P w k)
    (hb : 0 ≤ B) (hf : ∀ s z, ‖f s z‖ ≤ B) :
    Control m P w (fun s z => k s z • f s z) := by
  refine hk.scale hb ?_
  intro s z
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf s z) (norm_nonneg _)

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

omit [NormedSpace ℝ E] in
theorem subtract (hf : Control m P w f) (hg : Control m P w g) (hw : ∀ s, 0 ≤ w s) :
    Control m P w (fun s z => f s z - g s z) := by
  have hneg : Control m P w (fun s z => -g s z) :=
    hg.mono fun _ _ => le_of_eq (norm_neg _)
  exact (hf.add hneg hw).of_eq fun _ _ => sub_eq_add_neg _ _

end Operations

namespace Energy

variable (h : Energy m P d N e t X u)
include h

theorem v (hn : α.length ≤ N) :
    Control m P (Slice.weight P d α.length (α.count t))
      (fun s z => (data (mixed e α (u s) (X s z))).v) :=
  (h.state α hn).mono fun _ _ => norm_fst_le _

theorem k (i : ι) (hn : α.length ≤ N) :
    Control m P (Slice.weight P d α.length (α.count t))
      (fun s z => (data (mixed e α (u s) (X s z))).k i) :=
  (h.slope α hn).mono fun _ _ => norm_le_pi_norm _ i

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

theorem Y_control (hb : Bounds e j X c B) (i : ι) (hn : α.length ≤ N) :
    Control m P (Slice.weight P d α.length (α.count t))
      (fun s z => (c s (X s z)).Y (data (mixed e α (u s) (X s z))) i) := by
  have hw : Control m P (Slice.weight P d α.length (α.count t))
      (fun s z => (data (mixed e α (u s) (X s z))).w i) :=
    (h.state α hn).mono fun _ _ => (norm_le_pi_norm _ i).trans (norm_snd_le _)
  exact subtract hw (apply_scalar (h.k i hn) hb.nonneg hb.V) (fun s => (positive _ _ _ _ s).le)

theorem Z_control (hb : Bounds e j X c B) (hn : α.length ≤ N) :
    Control m P (Slice.weight P d α.length (α.count t))
      (fun s z => Z e α (c s) (u s) (X s z)) := by
  have hw (s : T) := (Slice.positive P d α.length (α.count t) s).le
  refine (apply_matrix (h.v hn) hb.nonneg hb.M).add ?_ hw
  exact Control.sum Finset.univ
    (fun i s z => (c s (X s z)).C i ((c s (X s z)).Y (data (mixed e α (u s) (X s z))) i))
    hw (fun i _ => apply_matrix (h.Y_control hb i hn) hb.nonneg (hb.C i))

theorem T_control (hb : Bounds e j X c B) (hn : α.length ≤ N) :
    Control m P (Slice.weight P d α.length (α.count t))
      (fun s z => (c s (X s z)).T (data (mixed e α (u s) (X s z))) (change e j (c s) (X s z))) := by
  have hw (s : T) := (Slice.positive P d α.length (α.count t) s).le
  refine (apply_matrix (h.v hn) hb.nonneg hb.dM).add ?_ hw
  refine Control.sum Finset.univ (fun i s z =>
    (change e j (c s) (X s z)).C i ((c s (X s z)).Y (data (mixed e α (u s) (X s z))) i) -
      (data (mixed e α (u s) (X s z))).k i •
        (c s (X s z)).C i (change e j (c s) (X s z)).V) hw ?_
  intro i _
  refine subtract (apply_matrix (h.Y_control hb i hn) hb.nonneg (hb.dC i))
    (apply_scalar (h.k i hn) (mul_nonneg hb.nonneg hb.nonneg) ?_) hw
  intro s z
  exact ((c s (X s z)).C i).le_opNorm _ |>.trans
    (mul_le_mul (hb.C i s z) (hb.dV s z) (norm_nonneg _) hb.nonneg)

/-- The next word has length at most N and exactly the original time
count. The coefficient term retains the original order α. -/
theorem loss_control (hb : Bounds e j X c B) (hu : ∀ s, ContDiff ℝ ∞ (u s))
    (hj : j ≠ t) (hn : α.length < N) :
    Control m P (Selection.adjusted P d α.length (α.count t) (-9/10))
      (fun s z => directional e j (Z e α (c s) (u s)) (X s z)) := by
  have hlen : (α ++ [j]).length ≤ N := by
    rw [List.length_append, List.length_singleton]
    exact hn
  have next := (h.Z_control hb hlen).relax
    (v := Selection.adjusted P d α.length (α.count t) (-9/10)) (by
      intro s
      rw [Selection.adjusted, div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _), mul_comm]
      simpa only [Slice.weight, Exchange.weight, List.length_append, List.length_singleton,
        List.length_cons, List.count_append, List.count_cons_of_ne hj, List.count_nil,
        Nat.add_zero] using Exchange.weight_step hj (P.pos s) (P.small s) (Weights.s₀ d) α)
  have err := (h.T_control hb hn.le).relax
    (v := Selection.adjusted P d α.length (α.count t) (-9/10)) (by
      intro s
      rw [Selection.adjusted, div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _)]
      apply le_mul_of_one_le_right (Slice.positive P d α.length (α.count t) s).le
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge
        (P.pos s) (P.small s) (show (-9/10 : ℝ) ≤ 0 by norm_num))
  exact (next.add err (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le)).of_eq
    (fun s z => derivative (hb.regular s z) e j α (hu s))

/-- Section 10, equation (loss), with the actual transverse derivative
inside the weighted square integral on each slice. -/
theorem loss (hb : Bounds e j X c B) (hu : ∀ s, ContDiff ℝ ∞ (u s))
    (hX : ∀ s, Continuous (X s)) (hj : j ≠ t) (hn : α.length < N) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, Slice.weight P d α.length (α.count t) s *
      Exchange.size m (P.J s) (fun z => directional e j (Z e α (c s) (u s)) (X s z)) ≤
      L * P.μ s ^ (-9/10 : ℝ) * P.F s := by
  obtain ⟨L,hL,he⟩ := (h.loss_control hb hu hj hn).estimate
    (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le)
    (fun s => continuous_iff_continuousAt.mpr fun z =>
      ((hb.regular s z).continuous e j α (hu s)).comp (hX s).continuousAt)
  refine ⟨L,hL,?_⟩
  intro s
  have hr := he s
  rw [Selection.adjusted, div_mul_eq_mul_div,
    div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _)] at hr
  rwa [mul_right_comm L]

/-- For finitely many directions the constant can be fixed before α.
This includes the transition from length N - 1 to length N. -/
theorem loss_all [Fintype κ] (hb : Bounds e j X c B) (hu : ∀ s, ContDiff ℝ ∞ (u s))
    (hX : ∀ s, Continuous (X s)) (hj : j ≠ t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List κ, α.length < N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m (P.J s) (fun z => directional e j (Z e α (c s) (u s)) (X s z)) ≤
      L * (P.μ s ^ (-9/10 : ℝ) * P.F s) := by
  cases N with
  | zero => exact ⟨0,le_rfl,fun _ hn => False.elim (Nat.not_lt_zero _ hn)⟩
  | succ n =>
    simp only [Nat.lt_succ_iff]
    refine Composition.uniform_words (ι := κ) (N := n) (B := fun s => P.μ s ^ (-9/10 : ℝ) * P.F s)
      (fun s => mul_nonneg (Real.rpow_pos_of_pos (P.pos s) _).le (P.nonneg s)) _ ?_
    intro α hn
    simpa only [mul_assoc] using h.loss (α := α) hb hu hX hj (Nat.lt_succ_of_le hn)

end Energy
end
end Cusp.ZLoss
