import MHDFourCusp.RecoveryProduct

/-!
# Spatial hits on the time column at lower orders

The only coefficient of the time column depending on the state is J.
A single spatial hit can therefore be estimated with √J still on the
time derivative. The other entries use the unweighted lower columns.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart HasD)
open Commutator (splits)
open scoped ContDiff

variable {q : Chart} {N : ℕ} {m U P T : ℝ} {x : Point}
  {α β γ : Word} {i j : Index}

theorem time_matrix (h : Smooth q x) (i : Index) (w : Q) :
    step i (operator q.e ∘ state q) x (Pi.single none w) =
      (0, (step i q.J x • w.2.2.1,0,0),0) := by
  let e : Point := Cartesian.e i
  have ht := (HasD.eval (((op_smooth h.regular).comp x h.packed).differentiableAt
      (by simp)) e).linear (ContinuousLinearMap.apply ℝ Rows (Pi.single none w))
  have hj := HasD.eval (h.valid.J_D e).diff e
  have hv := hj.smul (HasD.const x e w.2.2.1)
  rw [smul_zero, add_zero] at hv
  have hp := (HasD.const x e w.2.1.1).prod
    ((hv.prod (HasD.const x e ((0:PressureRows.Bundle),w.2.1.2))).prod
    (HasD.const x e ((0:State),w.2.2.2,w.2.1.2)))
  exact (ht.congr (Eventually.of_forall fun y => time_column q.e (state q y) w)).unique hp

theorem time_norm (h : Smooth q x) (i : Index) (w : Q) :
    ‖step i (operator q.e ∘ state q) x (Pi.single none w)‖ ≤ |step i q.J x| * ‖w‖ := by
  rw [time_matrix h]
  have hh : ‖w.2.2.1‖ ≤ ‖w‖ :=
    (norm_fst_le w.2.2).trans ((norm_snd_le w.2).trans (norm_snd_le w))
  have h' := norm_nonneg (step i q.J x • w.2.2.1)
  simp only [Prod.norm_def,norm_zero,max_self,max_eq_left h',max_eq_right h']
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

theorem lower_mem (hp : 0 < α.length) (hl : α.length < N) : α ∈ Hierarchy.lower N :=
  Finset.mem_erase.mpr ⟨List.ne_nil_of_length_pos hp,StripNorm.mem_lowWords.mpr hl⟩

theorem lower_pos (hα : α ∈ Hierarchy.lower N) : 0 < α.length :=
  List.length_pos_of_ne_nil (Finset.mem_erase.mp hα).1

theorem same_price (hl : β.length ≤ α.length) (ht : β.count none ≤ α.count none) :
    power β ≤ power α := by
  apply power_mono
  have hn : (β.length:ℝ) ≤ α.length := by exact_mod_cast hl
  have hc : (β.count none:ℝ) ≤ α.count none := by exact_mod_cast ht
  unfold degree Weights.degree
  linarith

theorem shorter_price (hl : β.length < α.length) (ht : β.count none ≤ α.count none + 1) :
    power β ≤ power α := by
  apply power_mono
  have hn : (β.length:ℝ) + 1 ≤ α.length := by exact_mod_cast hl
  have hc : (β.count none:ℝ) ≤ (α.count none:ℝ) + 1 := by exact_mod_cast ht
  unfold degree Weights.degree
  linarith

/-- Only a spatial hit with a time slot is excluded. -/
def ordinary (i : Index) (v : Grad Q) (j : Index) :=
  if i ≠ none ∧ j = none then 0 else v j

def extra (i : Index) (v : Grad Q) : Grad Q :=
  if i = none then 0 else Pi.single none (v none)

theorem separated (i : Index) (v : Grad Q) : v = ordinary i v + extra i v := by
  funext j
  by_cases hi : i = none
  · simp [ordinary,extra,hi]
  by_cases hj : j = none
  · subst j
    simp [ordinary,extra,hi]
  simp [ordinary,extra,hi,hj,Pi.single_apply]

theorem single_order (hp : ([i],γ) ∈ splits 1 α) (j : Index) :
    (j :: γ).length = α.length := by
  have hh := (Commutator.order_of_split hp).2
  simp only [List.length_cons,List.length_nil] at hh ⊢
  omega

theorem single_price (hp : ([i],γ) ∈ splits 1 α) (hj : ¬(i ≠ none ∧ j = none)) :
    power (j :: γ) ≤ power α := by
  have he := split_time hp
  refine same_price (single_order hp j).le ?_
  simp only [List.count_cons,beq_iff_eq,List.count_nil] at he ⊢
  split_ifs at * <;> first | omega | contradiction | tauto

def lossTerm (q : Chart) (N : ℕ) (m : ℝ) (x : Point) :=
  m ^ (-(3:ℝ)/10) * size q N m x

namespace Data
variable (h : Data q N m U x)
include h

theorem ordinary_bound (hα : α ∈ Hierarchy.lower N) (hp : ([i],γ) ∈ splits 1 α)
    (ht : 0 ≤ T) (hy : ∀ β ∈ Hierarchy.lower N, m ^ power β * ‖jet β (state q) x‖ ≤ T) :
    m ^ power α * ‖ordinary i (jet γ (gradient (state q)) x)‖ ≤ T := by
  apply weighted_pi _ (Real.rpow_pos_of_pos h.pos _).le
  intro j
  rw [ordinary]
  split
  · simpa using ht
  · rename_i hj
    rw [jet_gradient h.smooth.packed,← jet_cons]
    exact weaken h.pos h.small (single_price hp hj) (norm_nonneg _)
      (hy _ (lower_mem (by simp) ((single_order hp j).trans_lt (Hierarchy.below hα))))

theorem loss_nonneg : 0 ≤ lossTerm q N m x :=
  mul_nonneg (Real.rpow_pos_of_pos h.pos _).le (Real.sqrt_nonneg _)

theorem extra_jet (hα : α ∈ Hierarchy.lower N) (hp : ([i],γ) ∈ splits 1 α) :
    m ^ power α * (Real.sqrt (q.J x) * ‖jet (none :: γ) (state q) x‖) ≤ lossTerm q N m x := by
  have hl := single_order hp none
  have he : power (none :: γ) ≤ power α + 3/10 := by
    apply long_le hl.le
    have hc := split_time hp
    rw [List.count_cons_self]
    omega
  have hw := h.state_jet (α := none :: γ) (by simp) (hl.le.trans (Hierarchy.below hα).le)
  have hv := weaken h.pos h.small he (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hw
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv
    (Real.rpow_pos_of_pos h.pos (-(3:ℝ)/10)).le)
  rw [← mul_assoc (m ^ (-(3:ℝ)/10)),← Real.rpow_add h.pos,show -(3:ℝ)/10 + (power α + 3/10) = power α by ring]

theorem extra_bound (hα : α ∈ Hierarchy.lower N) (hp : ([i],γ) ∈ splits 1 α) :
    m ^ power α * ‖step i (operator q.e ∘ state q) x
      (extra i (jet γ (gradient (state q)) x))‖ ≤ U * lossTerm q N m x := by
  rw [extra]
  split
  · simpa using mul_nonneg h.nonneg h.loss_nonneg
  · rename_i hi
    have hw := (Real.rpow_pos_of_pos h.pos (power α)).le
    rw [jet_gradient h.smooth.packed,← jet_cons]
    refine (mul_le_mul_of_nonneg_left ((time_norm h.smooth i _).trans
      (mul_le_mul_of_nonneg_right (h.slope i hi) (norm_nonneg _))) hw).trans ?_
    rw [mul_assoc U,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.extra_jet hα hp) h.nonneg

end Data
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
