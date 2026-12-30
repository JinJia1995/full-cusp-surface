import MHDFourCusp.RecoveryProductRows
import MHDFourCusp.PressureValueIntegral

/-!
# Squared commutator estimates

Write the bounds using the same five-row square as in the geometric
energy. No factors of the volume of the cell occur in these bounds.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart)
open Hierarchy (sourceSq)

variable {q : Chart} {N : ℕ} {m U P : ℝ} {x : Point} {α : Word} {i : Index}
  {K : Set Q} {u : State} {r R δ B M L C : ℝ}

theorem raw_square (v : Rows) : StripNorm.rawSquare (extract v) ≤ 8 * ‖v‖^2 := by
  have hf := (norm_fst_le v.2).trans (norm_snd_le v)
  have hv := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le v.2.1).trans hf) 2
  have hj := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 2
  rw [Real.norm_eq_abs,sq_abs] at hj
  have hc := StripNorm.Frozen.array_bound v.2.1.2.1
    ((norm_fst_le v.2.1.2).trans ((norm_snd_le v.2.1).trans hf))
  have hk := StripNorm.Frozen.array_bound v.2.1.2.2
    ((norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans hf))
  have hw := StripNorm.Frozen.array_bound v.2.2.2.1
    ((norm_fst_le v.2.2.2).trans ((norm_snd_le v.2.2).trans
      ((norm_snd_le v.2).trans (norm_snd_le v))))
  norm_num [Fintype.card_fin] at hc hk hw
  simp only [StripNorm.rawSquare,extract]
  linarith only [hv,hc,hk,hw,hj]

theorem rough_rows {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : TopTest.Jet ι E) : j.roughRows ≤ StripNorm.rawSquare j.e := by
  unfold TopTest.Jet.roughRows StripNorm.rawSquare
  linarith only [sq_nonneg ‖j.e.v‖,Equivalence.sq_nonnegative j.e.compat,sq_nonneg j.e.j]

theorem rough_le (g : Bounds q.e u r R δ B M L C K) (h : Smooth q x)
    (hk : state q x ∈ K) (hj : q.J x ≤ 1) (hn : 2 ≤ α.length) :
    Top.roughSq q α x ≤ TopTest.Jet.roughCost (Fin 2) M L * sourceSq q α x := by
  obtain ⟨a,_,hh⟩ := g.test.estimates
  obtain ⟨he,_⟩ := hh _ hk h.valid.positive.le hj
  let j := h.tested hn 1
  have hf := g.test.form _ hk
  rw [show Top.form (state q x) = j.A from rfl] at hf
  rw [show (symbols q.e).coeff (state q x) = j.c from rfl] at he
  have hh' := (j.rough_square he hf).trans (mul_le_mul_of_nonneg_left (rough_rows j)
    (TopTest.Jet.roughCost_nonneg _ _ _))
  exact (mul_le_of_le_one_left (j.square_nonneg _ _) hj).trans hh'

theorem weight_fine (hm : 0 < m) (α : Word) :
    (m ^ (power α + 3/10))^2 = m ^ (2 * power α) * m ^ ((3:ℝ)/5) := by
  rw [sq_weight hm.le,← Real.rpow_add hm]
  congr 1
  ring

theorem weight_rough (hm : 0 < m) (α : Word) :
    (m ^ (power α + 3/10) * Real.sqrt m)^2 =
      m ^ ((8:ℝ)/5) * m ^ (2 * power α) := by
  rw [mul_pow,weight_fine hm,Real.sq_sqrt hm.le,← Real.rpow_add hm]
  conv_lhs => rhs;rw [← Real.rpow_one m]
  rw [← Real.rpow_add hm,← Real.rpow_add hm]
  congr 1
  ring

namespace Data
variable (h : Data q N m U x)
include h

theorem fine_sq {a D : ℝ} (ha : 0 ≤ a)
    (he : m ^ (power α + 3/10) * a ≤ D * size q N m x) :
    m ^ (2 * power α) * m ^ ((3:ℝ)/5) * a^2 ≤ D^2 * density q N m x := by
  have hh := pow_le_pow_left₀ (mul_nonneg (Real.rpow_pos_of_pos h.pos _).le ha) he 2
  rwa [mul_pow,weight_fine h.pos,mul_pow,h.size_sq] at hh

variable (c : Coefficients q N m P x)
include c

theorem reduced_sq (hn : 1 ≤ N) (ha : α.length = N) (hp : 1 ≤ power α) :
    m ^ (2 * power α) * m ^ ((3:ℝ)/5) * reducedSq q α x ≤
      reducedCost N U P ^ 2 * density q N m x :=
  h.fine_sq (norm_nonneg _) (h.reduced_bound c hn ha hp)

theorem shorter_sq (hn : 2 ≤ N) (ha : α.length = N) (hp : 1 ≤ power α) (hi : i ∈ α) :
    m ^ (2 * power α) * m ^ ((3:ℝ)/5) * lowerSq q (α.erase i) x ≤
      rowCost N U P ^ 2 * density q N m x :=
  h.fine_sq (norm_nonneg _) (h.shorter_bound c hn ha hp hi)

theorem source_sq (hn : 0 < α.length) (ha : α.length ≤ N) :
    m ^ ((8:ℝ)/5) * m ^ (2 * power α) * sourceSq q α x ≤
      (8 * rowCost N U P ^ 2) * density q N m x := by
  let r := error α (operator q.e) (forcing q.e) (state q) x
  have he := h.complete_bound c hn ha
  rw [scale,← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr h.smooth.valid.positive)] at he
  have hw : 0 ≤ m ^ (power α + 3/10) := (Real.rpow_pos_of_pos h.pos _).le
  have hg : m ^ (power α + 3/10) * Real.sqrt m * ‖r‖ ≤
      rowCost N U P * size q N m x := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h.spacing)
      (mul_nonneg hw (norm_nonneg _))).trans he
  have hh := pow_le_pow_left₀ (mul_nonneg (mul_nonneg hw (Real.sqrt_nonneg _))
    (norm_nonneg _)) hg 2
  rw [mul_pow,weight_rough h.pos,mul_pow,h.size_sq] at hh
  refine (mul_le_mul_of_nonneg_left (raw_square r)
    (mul_nonneg (Real.rpow_pos_of_pos h.pos _).le (Real.rpow_pos_of_pos h.pos _).le)).trans ?_
  rw [mul_left_comm _ 8,mul_assoc (8:ℝ)]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

end Data
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
