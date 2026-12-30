import MHDFourCusp.TiltedInteriorStateTame

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy)
open scoped ContDiff

/-- The scalar clock norm transfers from the coefficient space to
the actual frozen test space, without a new clock hypothesis. -/
theorem clockScalar_jet_norm_le {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Nontrivial G]
    (l : Point → ℝ) (x : Point) (β : Word) (hl : ContDiffAt ℝ ∞ l x) :
    ‖jet β (clockScalar (F := E) l) x‖ ≤ ‖jet β (clockScalar (F := G) l) x‖ := by
  let M (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ V)
  have h (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :
      jet β (clockScalar (F := V) l) x = jet β l x • ContinuousLinearMap.id ℝ V :=
    jet_linear hl (M V) β
  have hE : ‖jet β l x • ContinuousLinearMap.id ℝ E‖ ≤
      ‖jet β l x‖ * ‖ContinuousLinearMap.id ℝ E‖ :=
    ContinuousLinearMap.opNorm_smul_le _ _
  have hG : ‖jet β l x‖ ≤ ‖jet β l x • ContinuousLinearMap.id ℝ G‖ := by
    obtain ⟨v,hv⟩ := exists_ne (0 : G)
    have hv' := (jet β l x • ContinuousLinearMap.id ℝ G).le_opNorm v
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,norm_smul] at hv'
    exact le_of_mul_le_mul_right hv' (norm_pos_iff.mpr hv)
  rw [h E,h G]
  exact hE.trans ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hG)

/-- The fixed first array used at an endpoint has both the low bound
and the weak energy bound. In a pure clock hit use the latter, so no
constant independent of the solution is introduced into the energy. -/
theorem gradient_units_endpoint_budget
    (q : Chart) (F : Point → Point) (x : Point) (N : ℕ) (m ε U : ℝ)
    (hm : 0 < m) (hJ : 0 ≤ q.J (F x)) (hJ₁ : q.J (F x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hU : 1 ≤ U) (hN : 1 ≤ N)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hLow : ∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) :
    let ξ := gradientUnits ε (gradient (state q ∘ F) x)
    ‖ξ‖ ≤ ε*U ∧
      Real.sqrt (q.J (F x)) * ‖ξ‖ ≤ pulledScaledSize q F ε N m x := by
  intro ξ
  let z := state q ∘ F
  let w := fun i : Index => jet [i] z x
  have hstep (i : Index) : ξ i = inputUnits ε (w i) := by
    change inputUnits ε (step i z x) = inputUnits ε (jet [i] z x)
    rw [jet_cons] <;> rfl
  have hweights (i : Index) : low [i] = 0 ∧ power [i] = 0 := by
    have hd : degree [i] ≤ 6/5 := by simpa using degree_hi [i]
    rw [low,power_eq,max_eq_left (by linarith : degree [i]-12 ≤ 0),
      max_eq_left (by linarith : degree [i]-96/5 ≤ 0)]
    exact ⟨rfl,rfl⟩
  have hL (i : Index) : ‖ξ i‖ ≤ ε*U := by
    have h := hLow [i] (by simpa using hN) (by simp; omega)
    rw [(hweights i).1,Real.rpow_zero,one_mul] at h
    have hNrm : LowerMatrix.normalized ε ∘ z = fun y => (ε⁻¹ • inputUnits ε) (z y) :=
      funext fun y => normalized_inputUnits ε he.ne' (z y)
    change ‖jet [i] (LowerMatrix.normalized ε ∘ z) x‖ ≤ U at h
    rw [hNrm,jet_linear hz (ε⁻¹ • inputUnits ε),ContinuousLinearMap.smul_apply,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he] at h
    rw [hstep]
    simpa [w,mul_comm] using h
  have hw (i : Index) : Real.sqrt (q.J (F x)) * ‖ξ i‖ ≤ pulledScaledSize q F ε N m x := by
    have h := (pulled_scaled_geometry_and_state q F ε x (α := [i]) hm hJ hJ₁ (by simp)
      (by simpa using hN)).2
    rw [(hweights i).2,Real.rpow_zero,one_mul] at h
    rw [hstep]
    exact (mul_le_mul_of_nonneg_left (inputUnits_norm ε he.le he₁ _) (Real.sqrt_nonneg _)).trans h
  constructor
  · exact (pi_norm_le_iff_of_nonneg (mul_nonneg he.le (zero_le_one.trans hU))).mpr hL
  · let S := pulledScaledSize q F ε N m x
    have hh : ‖Real.sqrt (q.J (F x)) • ξ‖ ≤ S := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
      intro i
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hw i
    rwa [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at hh

/-- All clock branches of the native endpoint remainder are tested
against one frozen column. The coefficient word is strictly shorter
than the original word. -/
theorem endpoint_lower_clock_bound
    (E : Rows →L[ℝ] TestBlock) (O : Point → Grad Q →L[ℝ] Rows)
    (ξ : Grad Q) (l : ClockBranch → Point → ℝ) (x : Point) (α : Word)
    (N : ℕ) (m J ε U C P Γ S : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hJ : 0 < J)
    (he : 0 < ε) (hU : 1 ≤ U) (hC : 0 ≤ C) (hP : 0 ≤ P) (hΓ : 0 ≤ Γ) (hS : 0 ≤ S)
    (hα : α.length ≤ N) (hp : 1 ≤ power α)
    (hO : ContDiffAt ℝ ∞ O x)
    (hOT : Tame N m (S/(ε*Real.sqrt J)) C O x)
    (hξ : ‖ξ‖ ≤ ε*U) (hξw : Real.sqrt J*‖ξ‖ ≤ S)
    (hMask : ∀ ν, ‖clockMaskCLM ν‖ ≤ P)
    (hClock : ∀ ν β, β.length ≤ N → ‖jet β (clockScalar (F := TestBlock) (l ν)) x‖ ≤ Γ) :
    let R := fun ν y => E (O y (clockMaskCLM ν ξ))
    m ^ (power α-3/5) * (Real.sqrt J * ‖∑ ν : ClockBranch, lowerClock (l ν) α (R ν) x‖) ≤
      4 * (2:ℝ)^N * (Γ * (‖E‖ * C * P * U * S)) := by
  intro R
  let r := m ^ (power α-3/5)
  let s := Real.sqrt J
  let K := Γ*(‖E‖*C*P*U*S)
  have hU₀ := zero_le_one.trans hU
  have hr : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hs : 0 < s := Real.sqrt_pos_of_pos hJ
  have hr₁ : r ≤ 1 := by
    dsimp only [r]
    exact Real.rpow_le_one hm.le hm₁ (by linarith)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hR (ν : ClockBranch) (β : Word) :
      jet β (R ν) x = E (jet β O x (clockMaskCLM ν ξ)) := by
    change jet β (fun y => E (O y (clockMaskCLM ν ξ))) x = _
    rw [jet_linear (hO.clm_apply contDiffAt_const) E β]
    apply congrArg E
    exact jet_linear hO (ContinuousLinearMap.apply ℝ Rows (clockMaskCLM ν ξ)) β
  have hn (ν : ClockBranch) (β : Word) :
      ‖jet β (R ν) x‖ ≤ ‖E‖ * (‖jet β O x‖ * (P*‖ξ‖)) := by
    rw [hR]
    exact (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((jet β O x).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((clockMaskCLM ν).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right (hMask ν) (norm_nonneg ξ)))
        (norm_nonneg _))) (norm_nonneg E))
  have hb (ν : ClockBranch) (β : Word) (hβ : β.length < α.length)
      (ht : β.count none ≤ α.count none) :
      r * (s*‖jet β (R ν) x‖) ≤ ‖E‖*C*P*U*S := by
    have hu : β.length ≤ N := by omega
    have aux : r * (s * (‖jet β O x‖ * ‖ξ‖)) ≤ C*U*S := by
      by_cases hb : β = []
      · subst β
        have ho := hOT.value
        calc
          _ = (r*‖jet [] O x‖)*(s*‖ξ‖) := by ring
          _ ≤ C*S := mul_le_mul
            ((mul_le_of_le_one_left (norm_nonneg _) hr₁).trans ho) hξw (by positivity) hC
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hU hS) hC
      · have hβp := List.length_pos_of_ne_nil hb
        have hw := weaken hm hm₁ (short_le hp hβ (by omega)) (norm_nonneg _) ((hOT β hu).high hβp)
        calc
          _ = (r*‖jet β O x‖)*(s*‖ξ‖) := by ring
          _ ≤ (C*(S/(ε*s))) * (s*(ε*U)) :=
            mul_le_mul hw (mul_le_mul_of_nonneg_left hξ hs.le) (by positivity) (by positivity)
          _ = _ := by field_simp [he.ne',hs.ne'] <;> ring
    calc
      _ ≤ r * (s*(‖E‖*(‖jet β O x‖*(P*‖ξ‖)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn ν β) hs.le) hr
      _ = (‖E‖*P) * (r*(s*(‖jet β O x‖*‖ξ‖))) := by ring
      _ ≤ (‖E‖*P)*(C*U*S) := mul_le_mul_of_nonneg_left aux (by positivity)
      _ = _ := by ring
  have hOne (ν : ClockBranch) : r * (s * ‖lowerClock (l ν) α (R ν) x‖) ≤ (2:ℝ)^N*K := by
    rw [← mul_assoc, lowerClock, terms]
    let f := fun a : Word × Word =>
      jet a.1 (clockScalar (F := TestBlock) (l ν)) x (jet a.2 (R ν) x)
    have hterm (a : Word × Word) (ha : a ∈ Cusp.Commutator.splits 1 α) :
        (r*s)*‖f a‖ ≤ K := by
      rcases a with ⟨β,γ⟩
      have hh := Cusp.Commutator.order_of_split ha
      have ht := split_time ha
      have hc := hClock ν β (by omega)
      have hb₁ := hb ν γ (by omega) (by omega)
      have hnorm := ((jet β (clockScalar (F := TestBlock) (l ν)) x).le_opNorm
        (jet γ (R ν) x)).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
      calc
        _ ≤ (r*s) * (Γ*‖jet γ (R ν) x‖) :=
          mul_le_mul_of_nonneg_left hnorm (mul_nonneg hr hs.le)
        _ = Γ*(r*(s*‖jet γ (R ν) x‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hb₁ hΓ
    have hn := sum_le (Cusp.Commutator.splits 1 α) f (mul_nonneg hr hs.le) hterm
    have hlen : ((Cusp.Commutator.splits 1 α).length : ℝ) ≤ (2:ℝ)^N := by
      exact_mod_cast (splits_length 1 α).trans (Nat.pow_le_pow_right (by decide) hα)
    exact hn.trans (mul_le_mul_of_nonneg_right hlen hK)
  change r*(s*‖∑ ν : ClockBranch, lowerClock (l ν) α (R ν) x‖) ≤ _
  rw [← mul_assoc]
  calc
    _ ≤ (r*s) * (∑ ν : ClockBranch, ‖lowerClock (l ν) α (R ν) x‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg hr hs.le)
    _ ≤ ∑ _ν : ClockBranch, (2:ℝ)^N*K := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ν _ => by simpa only [mul_assoc] using hOne ν
    _ = _ := by simp [ClockBranch,K,mul_assoc]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.endpoint_lower_clock_bound
