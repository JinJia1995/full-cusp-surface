import MHDFourCusp.PressureTopIntegral
import YMomentAux
import ValueRate

/-!
# Exchanging one time derivative in the top mixed pairing

The two value equations come from the physical solution. Exchanging
one time letter for a transverse letter preserves the full number
of derivatives. At high order the square of the weight therefore
gains μ^(3/5). No plane reference is subtracted.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Set Topology
open PressureRows (Chart Eigen)
open PressureEnergy (Box)
open scoped ContDiff

namespace Top
def rhs (q : Chart) := ValueRate.rhs (symbols q.e) ∘ state q

/-- A spatial word contributes zero to the mixed term. Keep it unchanged
also in upper bounds that have replaced the time count by the total order.
Prepending a spatial derivative there would require order N+1. -/
def shift (α : Word) (i : Fin 2) :=
  if none ∈ α then Exchange.shift none (sideIndex i) α else α

theorem shift_eq {α : Word} (ht : none ∈ α) (i : Fin 2) :
    shift α i = sideIndex i :: α.erase none := by
  rw [shift, if_pos ht]
  clear ht
  unfold Exchange.shift
  congr 1
  induction α with
  | nil => rfl
  | cons j α ih =>
    simp only [List.erase_cons, beq_iff_eq, ih]

def Y (q : Chart) (α : Word) (i : Fin 2) := (base q).Y (field q α) i

def Vpair (q : Chart) (β : Word) (x : Point) := jet β (rhs q) x

def valueSq (q : Chart) (β : Word) (x : Point) := q.J x * ‖Vpair q β x‖^2

theorem shifted {α : Word} (ht : none ∈ α) (i : Fin 2) :
    (shift α i).length = α.length ∧ count α = count (shift α i) + 1 := by
  have hy : sideIndex i ≠ none := by simp [sideIndex]
  obtain ⟨hn,hp⟩ := Exchange.shift_counts ht hy
  rw [shift, if_pos ht]
  refine ⟨hn,?_⟩
  rw [← count_eq, ← count_eq, StripNorm.timeCount, StripNorm.timeCount]
  exact_mod_cast hp.symm

theorem shift_length (α : Word) (i : Fin 2) :
    (shift α i).length = α.length := by
  by_cases ht : none ∈ α
  · exact (shifted ht i).1
  · rw [shift, if_neg ht]

theorem gain {b : Box} {q : Chart} {t : ℝ} {N : ℕ} (hm : 0 < μ b q t)
    (hn : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    {α : Word} (ht : none ∈ α) (i : Fin 2) :
    weight b q N α t =
      (μ b q t ^ ((3:ℝ)/10))^2 * weight b q N (shift α i) t := by
  have hp : 0 ≤ count (shift α i) := Nat.cast_nonneg _
  have he := Weights.top_exchange hn hp
  rw [weight, weight, power_eq, power_eq, (shifted ht i).2, pow_two, ← Real.rpow_add hm,
    ← Real.rpow_add hm]
  congr 1
  linarith only [he]

end Top
open Top
variable {q : Chart} {x : Point} {α : Word}

namespace Smooth
variable (h : Smooth q x)
include h

theorem values :
    step none q.U =ᶠ[𝓝 x] (fun y => (rhs q y).1) ∧
    step none q.Φ =ᶠ[𝓝 x] (fun y => (rhs q y).2) := by
  constructor
  · filter_upwards [h.valid.germ] with y hy
    change _ = -(q.frame y).G - (q.frame y).σ • (q.frame y).F
    exact hy.values.2.trans (by rw [neg_smul]; abel)
  · exact h.valid.germ.mono fun _ he => he.values.1

theorem rhs_regular : ContDiffAt ℝ ∞ (rhs q) x :=
  (ValueRate.rhs_smooth h.regular).comp x h.packed

theorem value_cont (β : Word) : ContinuousAt (valueSq q β) x :=
  h.frame.J.continuousAt.mul ((jet_smooth h.rhs_regular β).continuousAt.norm.pow 2)

theorem time_exchange (ht : none ∈ α) (i : Fin 2) :
    ((field q α x).w i,(field q α x).k i) = Vpair q (shift α i) x := by
  have hw := jet_linear h.packed (transverseState i) α
  have hk := jet_linear h.packed (slope i) α
  have hw' := jet_linear h.rhs_regular (ContinuousLinearMap.fst ℝ State ℝ) (shift α i)
  have hk' := jet_linear h.rhs_regular (ContinuousLinearMap.snd ℝ State ℝ) (shift α i)
  apply Prod.ext
  · refine hw.symm.trans (Eq.trans ?_ hw')
    change jet α (step (sideIndex i) q.U) x = _
    rw [← restore (step_smooth h.U (sideIndex i)) ht,
      (jet_congr (swap h.U none (sideIndex i)) (α.erase none)).self_of_nhds]
    have hs := (jet_congr h.values.1 (shift α i)).self_of_nhds
    rw [shift_eq ht] at hs ⊢
    exact hs
  · refine hk.symm.trans (Eq.trans ?_ hk')
    change jet α (step (sideIndex i) q.Φ) x = _
    rw [← restore (step_smooth h.graph (sideIndex i)) ht,
      (jet_congr (swap h.graph none (sideIndex i)) (α.erase none)).self_of_nhds]
    have hs := (jet_congr h.values.2 (shift α i)).self_of_nhds
    rw [shift_eq ht] at hs ⊢
    exact hs

theorem exchange_Y (ht : none ∈ α) (i : Fin 2) :
    Y q α i x = (Vpair q (shift α i) x).1 - (Vpair q (shift α i) x).2 • q.V x := by
  rw [← h.time_exchange ht i]
  rfl

end Smooth


namespace Top

def side (e : Eigen) (i : Fin 2) (w : PressureRows.Args) :=
  transverse i w.1 + PressureRows.D (PressureRows.axis i) e.speed w •
    ContinuousLinearMap.id ℝ State

def Envelope (e : Eigen) (u : State) (r H : ℝ) : Prop :=
  ∀ w : PressureRows.Args, dist w (u,0) ≤ r →
    ‖metric w.1‖ ≤ H ∧ ∀ i, ‖side e i w‖ ≤ H

private theorem envelope_aux {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {w : PressureRows.Args} {m : PressureRows.Args → E}
    {C : Fin 2 → PressureRows.Args → F}
    (hm : ContinuousAt m w) (hc : ∀ j, ContinuousAt (C j) w) :
    ∃ r > (0:ℝ), ∃ H > (0:ℝ), ∀ z, dist z w ≤ r →
      ‖m z‖ ≤ H ∧ ∀ j, ‖C j z‖ ≤ H := by
  let f := fun z => ‖m z‖ + ‖C 0 z‖ + ‖C 1 z‖
  have ha : ContinuousAt f w := (hm.norm.add (hc 0).norm).add (hc 1).norm
  have hb : ∀ᶠ z in 𝓝 w, f z < f w + 1 :=
    ha.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,hr,hg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hb
  refine ⟨r,hr,f w + 1,by unfold f; positivity,?_⟩
  intro z hz
  have ht : f z < f w + 1 := hg hz
  refine ⟨le_trans ?_ ht.le,fun j => le_trans ?_ ht.le⟩
  · exact (le_add_of_nonneg_right (norm_nonneg (C 0 z))).trans
      (le_add_of_nonneg_right (norm_nonneg (C 1 z)))
  · fin_cases j
    · exact (le_add_of_nonneg_left (norm_nonneg (m z))).trans
        (le_add_of_nonneg_right (norm_nonneg (C 1 z)))
    · exact le_add_of_nonneg_left
        (add_nonneg (norm_nonneg (m z)) (norm_nonneg (C 0 z)))

theorem envelope {e : Eigen} {i : Family} {u : State} {d : ℝ}
    (h : e.Magnetosonic i u d) (hu : u ∈ oblique) :
    ∃ r > (0 : ℝ), ∃ H > (0 : ℝ), Envelope e u r H := by
  let w : PressureRows.Args := (u,0)
  have hs := h.smooth.self_of_nhds.1
  have hc (j : Fin 2) : ContinuousAt (side e j) w := by
    have hd : ContinuousAt (fun z : PressureRows.Args => transverse j z.1) w :=
      (symbol_smooth j.succ hu.1).continuousAt.comp (f := Prod.fst) continuousAt_fst
    have hs' : ContinuousAt (PressureRows.D (PressureRows.axis j) e.speed) w :=
      ((hs.fderiv_right (m := 0) (by simp)).clm_apply
        (contDiffAt_const (c := PressureRows.axis j))).continuousAt
    exact hd.add (hs'.smul continuousAt_const)
  have hm : ContinuousAt (fun z : PressureRows.Args => metric z.1) w :=
    ((metric_smooth hu.1).comp (f := Prod.fst) w contDiffAt_id.fst).continuousAt
  exact envelope_aux (E := LocalEnergy.Form State) (F := PressureRows.Mat) (m := fun z => metric z.1) (C := side e) hm hc

def gainCost (H R : ℝ) := H * (2 * H^2 * (4 * (1+R^2)))

theorem gainCost_nonneg {H : ℝ} (h : 0 ≤ H) (R : ℝ) :
    0 ≤ gainCost H R := by unfold gainCost; positivity

def image (q : Chart) (α : Word) (x : Point) :=
  Coupling.transverse (c q x) (field q α x)

private theorem sq_add (v w : State) : ‖v+w‖ ^ 2 ≤ 2 * (‖v‖^2 + ‖w‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans
    (by linarith only [sq_nonneg (‖v‖ - ‖w‖)])

private theorem image_bound {H R : ℝ} (ha : ‖A q x‖ ≤ H)
    (hc : ∀ i, ‖(c q x).C i‖ ≤ H) (hv : ‖q.V x‖ ≤ R) (ht : none ∈ α)
    (h : Smooth q x) :
    A q x (image q α x) (image q α x) ≤ gainCost H R *
      ∑ i, ‖Vpair q (shift α i) x‖ ^ 2 := by
  have hH := (norm_nonneg (A q x)).trans ha
  have hV : ‖q.V x‖^2 ≤ 1+R^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans (le_add_of_nonneg_left zero_le_one)
  have hy (i) : ‖(c q x).C i (Y q α i x)‖^2 ≤
      H^2 * (4 * (1+R^2) * ‖Vpair q (shift α i) x‖^2) := by
    have he := StripNorm.YMoment.pair_sq (le_add_of_nonneg_right (sq_nonneg _))
      hV (Vpair q (shift α i) x)
    apply (pow_le_pow_left₀ (norm_nonneg _) (((c q x).C i).le_opNorm _) 2).trans
    rw [mul_pow, h.exchange_Y ht]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg ((c q x).C i)) (hc i) 2) he
      (sq_nonneg _) (sq_nonneg _)
  have he : ‖image q α x‖^2 ≤ 2 * H^2 * (4 * (1+R^2)) *
      ∑ i, ‖Vpair q (shift α i) x‖ ^ 2 := by
    rw [image, Coupling.transverse, Fin.sum_univ_two, Fin.sum_univ_two]
    exact (sq_add _ _).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hy 0) (hy 1)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (by ring))
  have hz := (A q x).le_opNorm₂ (image q α x) (image q α x)
  rw [Real.norm_eq_abs,mul_assoc,← sq] at hz
  exact (le_abs_self _).trans (hz.trans ((mul_le_mul ha he (sq_nonneg _) hH).trans_eq
    (by unfold gainCost; ring)))

theorem image_estimate {u : State} {r H R : ℝ} (g : Envelope q.e u r H)
    (hw : dist (q.args x) (u,0) ≤ r) (hr : ‖state q x‖ ≤ R)
    (ht : none ∈ α) (h : Smooth q x) :
    A q x (image q α x) (image q α x) ≤ gainCost H R *
      ∑ i, ‖Vpair q (shift α i) x‖ ^ 2 := by
  obtain ⟨ha,hc⟩ := g _ hw
  have hv : ‖q.V x‖ ≤ R := by
    simp only [Prod.norm_def,max_le_iff] at hr
    exact hr.2.2.1
  exact image_bound ha hc hv ht h

end Top
end MHDFourCusp.MHD.PressureWord
end

