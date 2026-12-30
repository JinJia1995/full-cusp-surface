import MHDFourCusp.SmallChangeChain

/-!
# Uniform first variations in a small pressure chart

Changing the pressure unit multiplies R by ε and divides ℓ by ε.
The drift is linear in (V,W). Once these are measured in units of
ε² the remaining factor in the drift is exactly ε. In particular
differentiating the drift needs no estimate on the normal derivative
of the spacing.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallChange
open Cusp Top Set
open PressureRows (Eigen Chart)
open PressureEnergy (Dir partialD)
open SmallCoefficient (Low)
open scoped ContDiff

variable {e : Eigen} {K W : Set Q} {D ε P : ℝ} {q : Chart} {x : Point}

/-- After rescaling V and W the remaining factor is ε, including at
points where the weak variables themselves vanish. -/
theorem shift (he : q.e = e.scaled ε) (y : Point) :
    (c q y).σ = ε • ((symbols e).coeff (reduce (ε^2)⁻¹ (state q y))).σ := by
  change ((symbols q.e).coeff (state q y)).σ = _
  rw [he]
  let z := state q y
  let m := e.M (Normal.Symbols.uk z)
  change -(ε⁻¹ * e.ℓ (m z.2.2.1 + ∑ i, transverse i z.1 (z.2.2.2 i))) =
    ε • (-e.ℓ (m ((ε^2)⁻¹ • z.2.2.1) +
      ∑ i, transverse i z.1 ((ε^2)⁻¹ • z.2.2.2 i)))
  simp only [map_smul,← Finset.smul_sum,← smul_add,smul_eq_mul,mul_neg,← mul_assoc]
  by_cases h : ε = 0
  · simp [h]
  rw [sq,mul_inv,← mul_assoc,mul_inv_cancel₀ h,one_mul]

theorem polar (he : q.e = e.scaled ε) (y : Point) :
    (c q y).R = ε • ((symbols e).coeff (reduce 0 (state q y))).R := by
  change q.e.vector (q.args y) = _
  rw [he]
  rfl

theorem Control.drift (p : Control e K D P) (hD : 1 ≤ D) (hε : 0 < ε) (h₁ : ε ≤ 1)
    (he : q.e = e.scaled ε) (h : Smooth q x) (hk : state q x ∈ K) (low : Low q x ε D) :
    |(c q x).σ| ≤ P * ε ∧
      ∀ j, |partialD j (fun y => (c q y).σ) x| ≤ P * ε := by
  have hm := reduced_mem hk (weak_unit hε low.residual)
  have hf := (p.first.regular _ hm).smooth.σ
  have hg : ∀ i, ‖reduce (ε^2)⁻¹ (gradient (state q) x i)‖ ≤ D * 1 := by
    rw [mul_one]
    exact unit_gradient hD hε h₁ low
  constructor
  · rw [shift he,smul_eq_mul,abs_mul,abs_of_pos hε,mul_comm P]
    exact mul_le_mul_of_nonneg_left (p.first.bounds _ hm).speed hε.le
  intro j
  rw [show (fun y => (c q y).σ) =
    fun y => ε • ((symbols e).coeff (reduce (ε^2)⁻¹ (state q y))).σ from funext (shift he),
    ← Real.norm_eq_abs]
  exact (chain_smul h zero_le_one hε.le hg hf (p.dSigma _ hm) j).trans_eq
    (by rw [mul_one,mul_comm])

theorem Control.bound (p : Control e K D P) (hD : 1 ≤ D) (hε : 0 < ε) (h₁ : ε ≤ 1)
    (he : q.e = e.scaled ε) (h : Smooth q x) (hk : state q x ∈ K) (low : Low q x ε D) :
    Bounds q x ε P := by
  have hm : reduce 0 (state q x) ∈ reducedSet K D :=
    reduced_mem hk (by simpa using zero_le_one.trans hD)
  have hb := p.first.bounds _ hm
  have hf := (p.first.regular _ hm).smooth
  have hg := zero_gradient hD hε low
  obtain ⟨hs,hs'⟩ := p.drift hD hε h₁ he h hk low
  refine ⟨p.first.one,?_,?_,?_,?_,?_,?_,hs,?_,?_,?_,?_,?_,hs',?_,?_⟩
  · change ‖((symbols q.e).coeff (state q x)).M‖ ≤ P
    rw [he]
    exact hb.normal
  · exact hb.transverse
  · intro i
    change ‖((symbols q.e).coeff (state q x)).C i‖ ≤ P
    rw [he]
    exact hb.shift i
  · rw [polar he,norm_smul,Real.norm_eq_abs,abs_of_pos hε,mul_comm P]
    exact mul_le_mul_of_nonneg_left hb.polar hε.le
  · exact ((norm_fst_le _).trans low.residual).trans
      (mul_le_mul_of_nonneg_right p.low (sq_nonneg _))
  · change ‖q.e.ℓ‖ ≤ _
    rw [he]
    change ‖ε⁻¹ • e.ℓ‖ ≤ _
    refine (norm_smul_le (ε⁻¹) e.ℓ).trans ?_
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε),div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left p.row (inv_nonneg.mpr hε.le)
  · intro j
    change ‖partialD j (fun y => ((symbols q.e).coeff (state q y)).M) x‖ ≤ _
    rw [he]
    exact chain h hε.le hg hf.M hb.dM j
  · intro j i
    exact chain h hε.le hg (hf.D i) (p.dD _ hm i) j
  · intro j i
    change ‖partialD j (fun y => ((symbols q.e).coeff (state q y)).C i) x‖ ≤ _
    rw [he]
    exact chain h hε.le hg (hf.transverse i) (hb.dC i) j
  · intro j
    change ‖partialD j (fun y => (c q y).R) x‖ ≤ _
    rw [show (fun y => (c q y).R) =
      fun y => ε • ((symbols e).coeff (reduce 0 (state q y))).R from funext (polar he)]
    exact (chain_smul h hε.le hε.le hg hf.R hb.dR j).trans_eq (by ring)
  · intro j
    exact (weak_variation h low j).trans (mul_le_mul_of_nonneg_right p.low (sq_nonneg _))
  · intro j hj
    rw [spacing h]
    exact (low.other _ (nonlabel hj)).trans (mul_le_mul_of_nonneg_right p.low hε.le)
  · rw [spacing h]
    exact low.label.trans p.low

/-- The constant is chosen from the unscaled compact set before the
amplitude and chart. No lower bound for the spacing enters the choice. -/
theorem uniform (reg : NormalRows.Region (symbols e) K W) (hD : 1 ≤ D) :
    ∃ P ≥ (1 : ℝ), ∀ {q : Chart} {x : Point} {ε : ℝ},
      0 < ε → ε ≤ 1 → q.e = e.scaled ε → Smooth q x → state q x ∈ K →
      q.J x ≤ 1 → Low q x ε D → Bounds q x ε P := by
  obtain ⟨P,hP⟩ := control_exists reg D
  exact ⟨P,hP.first.one,fun hε h₁ he h hk _ low => hP.bound hD hε h₁ he h hk low⟩

end MHDFourCusp.MHD.PressureWord.SmallChange
end
