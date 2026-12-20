import SlabSystem

/-!
# The energy current of the undifferentiated difference

Freeze the principal operator at the first solution. The resulting source
is a sum of coefficient differences applied to spatial derivatives of
the second solution. Compactness gives a Lipschitz bound for each such
difference even when the state set is not convex.
-/
namespace Cusp.Cartesian
open Chain

variable {n K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {dir : Fin (n+1) → Index n} {C : Fin (n+1) → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {F : Fin (n+1) → E → LocalEnergy.Form E}

set_option maxHeartbeats 1600000 in
theorem zeroth_current (s : Reg.System e none dir C B F K N) (L : ℝ) (hL : 0 ≤ L) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (U V : Space n → E) (x : Space n),
      ContDiffAt ℝ 1 U x → ContDiffAt ℝ 1 V x → U x ∈ s.W → V x ∈ s.W →
      (directional e none U x + ∑ j, C j (U x) (directional e (dir j) U x) = 0) →
      (directional e none V x + ∑ j, C j (V x) (directional e (dir j) V x) = 0) →
      (∀ j, ‖directional e (dir j) U x‖ ≤ L) →
      (∀ j, ‖directional e (dir j) V x‖ ≤ L) →
      let Y := fun z => B (U z) (U z - V z) (U z - V z)
      let P := fun j z => F j (U z) (U z - V z) (U z - V z)
      ContDiffAt ℝ 1 Y x ∧ (∀ j, ContDiffAt ℝ 1 (P j) x) ∧
      directional e none Y x + (∑ j, directional e (dir j) (P j) x) ≤ H * Y x := by
  have hC (j) (w) (hw : w ∈ s.W) : ContDiffAt ℝ 1 (C j) w :=
    (s.hC j w hw).of_le (by simp)
  obtain ⟨M,hM,coef⟩ := Reg.coeff_uniform e none dir L s.compact s.hB s.hF hC
  choose R hR lip using fun j => Entry.compact_lipschitz s.compact (hC j)
  let Z := ∑ j, R j * L
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun j _ => mul_nonneg (hR j) hL
  let D := 2*M*Z + M + (Fintype.card (Fin (n+1)) : ℝ)*M
  have hD : 0 ≤ D := by unfold D; positivity
  have hH := div_nonneg hD s.pos.le
  refine ⟨D / s.lower,hH,?_⟩
  intro U V x hu hv here there eqU eqV gradU gradV Y P
  let q := U - V
  have hq : ContDiffAt ℝ 1 q x := hu.sub hv
  have hb := (s.hB _ here).comp x hu
  have hf (j) := (s.hF j _ here).comp x hu
  refine ⟨(hb.clm_apply hq).clm_apply hq,fun j => ((hf j).clm_apply hq).clm_apply hq,?_⟩
  have du := hu.differentiableAt le_rfl
  have dv := hv.differentiableAt le_rfl
  obtain ⟨size,db,df⟩ := coef U x du here gradU eqU
  have diff (i) : directional e i q x = directional e i U x - directional e i V x :=
    DFunLike.congr_fun (du.hasFDerivAt.sub dv.hasFDerivAt).fderiv (e i)
  have src : ‖directional e none q x +
      ∑ j, C j (U x) (directional e (dir j) q x)‖ ≤ Z * ‖q x‖ := by
    have identity : directional e none q x + ∑ j, C j (U x) (directional e (dir j) q x) =
        ∑ j, (C j (V x) - C j (U x)) (directional e (dir j) V x) := by
      simp only [diff,eq_neg_of_add_eq_zero_left eqU,eq_neg_of_add_eq_zero_left eqV,
        map_sub,ContinuousLinearMap.sub_apply,Finset.sum_sub_distrib]
      abel
    rw [identity,show Z = ∑ j, R j * L from rfl,Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have bound : ‖C j (V x) - C j (U x)‖ ≤ R j * ‖q x‖ := by
      have h := lip j (V x,U x) ⟨there,here⟩
      rw [dist_eq_norm,dist_comm,dist_eq_norm] at h
      exact h
    refine ((C j (V x) - C j (U x)).le_opNorm _).trans ?_
    refine (mul_le_mul bound (gradV j) (norm_nonneg _) (mul_nonneg (hR j) (norm_nonneg _))).trans_eq ?_
    ring
  have test := Reg.column_test (B := B ∘ U) (F := fun j => F j ∘ U)
    (e := e) (t := none) (σ := dir) (C := fun j => C j (U x)) (q := q) (x := x)
    hM hZ (norm_nonneg (q x)) (hb.differentiableAt le_rfl)
    (fun j => (hf j).differentiableAt le_rfl) (hq.differentiableAt le_rfl)
    (s.sym _ here) (fun j => s.symF j _ here) (fun j => s.fact j _ here)
    size db df le_rfl src
  exact test.trans (by
    have h := mul_le_mul_of_nonneg_left (s.metric _ here (q x)).1 hH
    rw [← mul_assoc,div_mul_cancel₀ _ s.pos.ne'] at h
    exact h)

end Cusp.Cartesian
