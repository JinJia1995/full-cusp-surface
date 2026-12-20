import FriedrichsCylinderEnergyContinuity
import FriedrichsJointQuotient
import FriedrichsExactJetBalance

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "X" => (Cylinder3 p q)
local notation "O" => (E →L[ℝ] E)

theorem one_jet_energy_continuous
    {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (W Wt : ℝ × X → E) (Wx : Fin 3 → ℝ × X → E)
    (B Bt : ℝ × X → O) (A C Cx : Fin 3 → ℝ × X → O) (R : ℝ × X → E)
    (hW : Continuous W) (hWt : Continuous Wt) (hWx : ∀ j, Continuous (Wx j))
    (hB : Continuous B) (hBt : Continuous Bt) (hC : ∀ j, Continuous (C j))
    (hCx : ∀ j, Continuous (Cx j))
    (hWtd : ∀ t x, HasDerivAt (fun r => W (r,x)) (Wt (t,x)) t)
    (hBtd : ∀ t x, HasDerivAt (fun r => B (r,x)) (Bt (t,x)) t)
    (hWxd : ∀ j t y, HasDerivAt (fun r : ℝ => W (t,cover3 (y+r • ax j))) (Wx j (t,cover3 y)) 0)
    (hCxd : ∀ j t y, HasDerivAt (fun r : ℝ => C j (t,cover3 (y+r • ax j))) (Cx j (t,cover3 y)) 0)
    (hSymB : ∀ z a b, ⟪B z a,b⟫_ℝ = ⟪a,B z b⟫_ℝ)
    (hSymC : ∀ j z a b, ⟪C j z a,b⟫_ℝ = ⟪a,C j z b⟫_ℝ)
    (hCA : ∀ j z, C j z = (B z).comp (A j z))
    (hEq : ∀ t ∈ I, ∀ x, Wt (t,x) + ∑ j, A j (t,x) (Wx j (t,x)) = R (t,x))
    {c : ℝ} (hc : 0 < c) (hCo : ∀ t ∈ I, ∀ x a, c * ‖a‖^2 ≤ ⟪a,B (t,x) a⟫_ℝ)
    {K : ℝ} (hK : 0 ≤ K)
    (hKb : ∀ t ∈ I, ∀ x, ‖B (t,x)‖ ≤ K ∧ ‖Bt (t,x)‖ ≤ K ∧
      ∀ j, ‖C j (t,x)‖ ≤ K ∧ ‖Cx j (t,x)‖ ≤ K)
    (M : ℝ → X → ℝ) {T : ℝ}
    (hM : ∀ t ∈ I, Integrable (M t) ∧ (∫ x, M t x) ≤ T)
    (hMW : ∀ t ∈ I, ∀ x, ‖W (t,x)‖^2 ≤ M t x)
    (hMR : ∀ t ∈ I, ∀ x, ‖R (t,x)‖^2 ≤ M t x) :
    ContinuousOn (fun t => ∫ x : X, ‖W (t,x)‖^2) I := by
  let u := fun t (x : X) => ‖W (t,x)‖^2
  let ut := fun t (x : X) => 2*⟪W (t,x),Wt (t,x)⟫_ℝ
  let v := fun t (x : X) => ⟪W (t,x),B (t,x) (W (t,x))⟫_ℝ
  let vt := fun t (x : X) => 2*⟪W (t,x),B (t,x) (Wt (t,x))⟫_ℝ + ⟪W (t,x),Bt (t,x) (W (t,x))⟫_ℝ
  let flux := fun t (x : X) j => ⟪W (t,x),C j (t,x) (W (t,x))⟫_ℝ
  let qd := fun t (x : X) j =>
    2*⟪W (t,x),C j (t,x) (Wx j (t,x))⟫_ℝ + ⟪W (t,x),Cx j (t,x) (W (t,x))⟫_ℝ
  let Q := fun n t j x => energyCutoff n x * flux t x j
  let D := fun n t j x => energyCutoffDirection n j x * flux t x j + energyCutoff n x * qd t x j
  let L := fun n t x => energyCutoff n x * (2*⟪W (t,x), B (t,x) (R (t,x))⟫_ℝ +
    ⟪W (t,x),Bt (t,x) (W (t,x))⟫_ℝ + ∑ j, ⟪W (t,x),Cx j (t,x) (W (t,x))⟫_ℝ) +
    ∑ j, energyCutoffDirection n j x * flux t x j
  have hsum (n : ℕ) (t : ℝ) (ht : t ∈ I) (x : X) :
      energyCutoff n x * vt t x = L n t x - ∑ j, D n t j x := by
    have he := exact_jet_balance (W (t,x)) (B (t,x)) (Bt (t,x)) (fun j => A j (t,x))
      (fun j => Cx j (t,x)) (Wt (t,x)) (R (t,x)) (fun j => Wx j (t,x)) (hEq t ht x)
    have hq : (vt t x + ∑ j, qd t x j) =
        2*⟪W (t,x),B (t,x) (R (t,x))⟫_ℝ + ⟪W (t,x),Bt (t,x) (W (t,x))⟫_ℝ +
        ∑ j, ⟪W (t,x),Cx j (t,x) (W (t,x))⟫_ℝ := by
      dsimp only [vt,qd]
      simpa only [hCA,ContinuousLinearMap.comp_apply] using he
    -- State the equation with the transport flux removed before integration.
    dsimp only [L,D]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    have h := congrArg (fun y : ℝ => energyCutoff n x * y) hq
    simp only [mul_add] at h
    linarith
  have hqC (t : ℝ) (j : Fin 3) : Continuous (fun x => flux t x j) :=
    (hW.inner ((hC j).clm_apply hW)).comp (continuous_const.prodMk continuous_id)
  have hqdC (t : ℝ) (j : Fin 3) : Continuous (fun x => qd t x j) :=
    ((continuous_const.mul (hW.inner ((hC j).clm_apply (hWx j)))).add
      (hW.inner ((hCx j).clm_apply hW))).comp (continuous_const.prodMk continuous_id)
  have hD (n : ℕ) (t : ℝ) (j : Fin 3) : Continuous (D n t j) :=
    ((energyCutoffDirection_continuous n j).mul (hqC t j)).add ((energyCutoff_continuous n).mul (hqdC t j))
  obtain ⟨k,hk,hcut⟩ := energyCutoffDirection_uniform (p := p) (q := q)
  let k' := K+k
  have hkk : K ≤ k' := le_add_of_nonneg_right hk
  have hkn : k ≤ k' := le_add_of_nonneg_left hK
  let N := (2*k' + 3*(k'+k'^2)) + k'
  have hN : 0 ≤ N := by dsimp [N,k']; positivity
  have hvTC : Continuous (fun z : ℝ × X => vt z.1 z.2) :=
    (continuous_const.mul (hW.inner (hB.clm_apply hWt))).add (hW.inner (hBt.clm_apply hW))
  refine cylinder_full_energy_continuous hI hIc u v ut vt
    (fun t _ => hW.norm.pow 2 |>.comp (continuous_const.prodMk continuous_id))
    (fun t _ => (hW.inner (hB.clm_apply hW)).comp (continuous_const.prodMk continuous_id))
    (continuous_const.mul (hW.inner hWt)).continuousOn hvTC.continuousOn
    ?_ (fun t _ x => exact_pair_hasDerivAt _ _ _ _ (hWtd t x) (hBtd t x) (hSymB (t,x)))
    ?_ ?_ hc (fun t ht x => ⟨sq_nonneg _,hCo t ht x _⟩) ax Q D L ?_ hsum (C := N*T) ?_
  · intro t _ x
    have h := HasDerivAt.inner ℝ (hWtd t x) (hWtd t x)
    simpa only [real_inner_self_eq_norm_sq,ut,real_inner_comm (Wt (t,x)) (W (t,x)), ← two_mul] using h
  · intro t ht
    apply (hM t ht).1.mono' ((hW.norm.pow 2 |>.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => by
      change ‖‖W (t,x)‖^2‖ ≤ M t x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hMW t ht x
  · intro t ht
    apply ((hM t ht).1.const_mul K).mono'
      ((hW.inner (hB.clm_apply hW)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    filter_upwards with x
    change ‖v t x‖ ≤ K * M t x
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖W (t,x)‖ * ‖B (t,x) (W (t,x))‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖W (t,x)‖ * (K * ‖W (t,x)‖) := mul_le_mul_of_nonneg_left
        (((B (t,x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hKb t ht x).1 (norm_nonneg _))) (norm_nonneg _)
      _ = K * ‖W (t,x)‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hMW t ht x) hK
  · intro n t _ j
    let r := 2*((n:ℝ)+1)
    have hz (x : X) (hx : x ∉ Icc (-r) r ×ˢ univ) : Q n t j x = 0 ∧ D n t j x = 0 := by
      have hx' : x ∉ Icc (-2*((n:ℝ)+1)) (2*((n:ℝ)+1)) ×ˢ univ := by
        simpa only [r,neg_mul] using hx
      simp [Q,D,energyCutoff_zero n x hx',energyCutoffDirection_zero n j x hx']
    refine ⟨cylinder_integrable_compact_core r _ ((energyCutoff_continuous n).mul (hqC t j))
      (fun x hx => (hz x hx).1),
      cylinder_integrable_compact_core r _ (hD n t j) (fun x hx => (hz x hx).2),hD n t j,?_⟩
    intro y
    have h := (energyCutoff_hasDerivAt (p := p) (q := q) n j y).mul (exact_pair_hasDerivAt _ _ _ _
      (hWxd j t y) (hCxd j t y) (by simpa using hSymC j (t,cover3 (p := p) (q := q) y)))
    simpa only [Q,D,flux,qd,zero_smul,add_zero,add_comm] using h
  · intro n t ht
    have hLC : Continuous (L n t) := by
      have he : L n t = fun x => energyCutoff n x * vt t x + ∑ j, D n t j x :=
        funext fun x => by have h := hsum n t ht x; linarith
      rw [he]
      exact ((energyCutoff_continuous n).mul (hvTC.comp
        (continuous_const.prodMk continuous_id))).add (continuous_finset_sum _ (fun j _ => hD n t j))
    have hpt (x : X) : ‖L n t x‖ ≤ N * M t x := by
      have hb := hKb t ht x
      have h := exact_jet_residual_bound (W (t,x)) (R (t,x)) (B (t,x)) (Bt (t,x))
        (fun j => C j (t,x)) (fun j => Cx j (t,x)) (energyCutoff n x)
        (fun j => energyCutoffDirection n j x) dataBump.nonneg dataBump.le_one
        (K := k') (hK.trans hkk) (hb.1.trans hkk) (hb.2.1.trans hkk)
        (fun j => (hb.2.2 j).1.trans hkk) (fun j => (hb.2.2 j).2.trans hkk)
        (fun j => (hcut n j x).trans hkn)
      rw [Fintype.card_fin] at h
      exact h.trans ((add_le_add
        (mul_le_mul_of_nonneg_left (hMW t ht x) (by positivity))
        (mul_le_mul_of_nonneg_left (hMR t ht x) (hK.trans hkk))).trans_eq (by dsimp [N]; ring))
    have hh := (hM t ht).1.const_mul N
    have hi := hh.mono' hLC.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
    exact ⟨hi, (integral_mono hi.norm hh hpt).trans (by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hM t ht).2 hN)⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.one_jet_energy_continuous
