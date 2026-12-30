import MHDFourCusp.EntranceProjectedLower
import MHDFourCusp.EntranceCurrentSignedRate

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen D Axis dy clockChange)
open Divergence (dt)
open scoped ContDiff

/-- Combine the four source components only after pairing them with the
same highest-order test. The clock hits and the projected value pieces
are not estimated by a critical inverse-spacing factor. -/
theorem mixed_component_pair
    (m p z a B₁ B₂ B₃ B₄ : ℝ) (S₁ L N : State)
    (P : (State × ℝ) →L[ℝ] State) (Q : State × ℝ)
    (hm : 0 < m) (hz : 0 ≤ z)
    (h₁ : m ^ (2*p) * (z * ‖S₁‖) ≤ B₁)
    (h₂ : m ^ (2*p) * (z * ‖Q‖) ≤ B₂)
    (h₃ : m ^ (2*p) * (z * ‖L‖) ≤ B₃)
    (h₄ : m ^ (2*p) * (z * ‖N‖) ≤ B₄) :
    m ^ (2*p) * (z * ‖S₁ + P Q - a • (L+N)‖) ≤
      B₁ + ‖P‖*B₂ + |a| *(B₃+B₄) := by
  let w := m ^ (2*p)
  have hw : 0 ≤ w := Real.rpow_nonneg hm.le _
  have hb : ‖S₁ + P Q - a • (L+N)‖ ≤ ‖S₁‖ + ‖P‖*‖Q‖ + |a| *(‖L‖+‖N‖) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_add_le _ _).trans (add_le_add_left (P.le_opNorm _) _)
    · rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
  calc
    _ ≤ w * (z * (‖S₁‖ + ‖P‖*‖Q‖ + |a| *(‖L‖+‖N‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hz) hw
    _ = w*(z*‖S₁‖) + ‖P‖*(w*(z*‖Q‖)) +
      |a| *(w*(z*‖L‖)+w*(z*‖N‖)) := by ring
    _ ≤ _ := add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (abs_nonneg _))

/-- The two mixed operators act as a single coefficient on each transverse
source. There is no separate division by either the clock or the spacing. -/
theorem mixed_image_pair
    (c : TimeCoeff) (a : Fin 2 → ℝ) (E : Fin 2 → State)
    (A₀ : LocalEnergy.Form State) (Z : State) (m p M : ℝ)
    (hm : 0 < m) (hM : 0 ≤ M) (B : Fin 2 → ℝ)
    (hA : ∀ u v : State, |A₀ u v| ≤ M*(‖u‖*‖v‖))
    (hE : ∀ i, m ^ (2*p) * (‖Z‖*‖E i‖) ≤ B i) :
    m ^ (2*p) * |A₀ Z (-(clockρ c a • clockT c E) + clockC c a (clockd c E))| ≤
      M * ∑ i, ‖-(clockρ c a • c.C i) + c.d i • clockC c a‖ * B i := by
  let T := fun i => -(clockρ c a • c.C i) + c.d i • clockC c a
  have hT :
      -(clockρ c a • clockT c E) + clockC c a (clockd c E) = ∑ i, T i (E i) := by
    simp only [T,clockT,clockd,Finset.smul_sum,map_sum,map_smul,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,
      Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [hT,map_sum]
  have hw : 0 ≤ m ^ (2*p) := Real.rpow_nonneg hm.le _
  calc
    _ ≤ m ^ (2*p) * ∑ i, |A₀ Z (T i (E i))| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw
    _ = ∑ i, m ^ (2*p) * |A₀ Z (T i (E i))| := Finset.mul_sum ..
    _ ≤ ∑ i, M * (‖T i‖ * B i) := by
      apply Finset.sum_le_sum
      intro i _
      have h1 := (hA Z (T i (E i))).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((T i).le_opNorm _) (norm_nonneg _)) hM)
      calc
        _ ≤ m ^ (2*p) * (M * (‖Z‖ * (‖T i‖ * ‖E i‖))) :=
          mul_le_mul_of_nonneg_left h1 hw
        _ = M * (‖T i‖ * (m ^ (2*p) * (‖Z‖ * ‖E i‖))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hE i) (norm_nonneg _)) hM
    _ = _ := (Finset.mul_sum ..).symm

/-- The actual mixed source from formula (4), with the weak source and
the strong projected remainder both measured on the same cut. -/
theorem entrance_mixed_pair_all
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (e : Eigen) (K : Set Q)
    (m ε P A B C₁ C₂ C₃ Γg Γa : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (he : 0 < ε) (he₁ : ε ≤ 1)
    (hA : 0 ≤ A) (hC₃ : 0 ≤ C₃) (hΓg : 0 ≤ Γg) (hΓa : 0 ≤ Γa)
    (heq : q.e = e.scaled ε) (hα : none ∈ α) (hp : 1 ≤ power α) (hN : α.length ≤ N)
    (ht : t dt = 1)
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hS : let F := affineClock t d₀ g
      ContDiffAt ℝ ∞ (state q ∘ F) x ∧ state q (F x) ∈ K)
    (hJ : let p := affineClock t d₀ g x; m ≤ q.J p ∧ q.J p ≤ 1)
    (hB : Products.Sup N m B (state q ∘ affineClock t d₀ g) x)
    (hC₁ : Products.Derivatives K N C₁ (ValueRate.rhs (symbols q.e)))
    (hC₂ : Products.Derivatives K N C₂
      (fderiv ℝ (valueProjection q.e (q.V (affineClock t d₀ g x)))))
    (hR : DifferentiableAt ℝ e.vector (q.args (affineClock t d₀ g x)))
    (hC : let p := affineClock t d₀ g x
      let f := e.frame (unpackValue (LowerMatrix.normalized ε (state q p)))
      SmallChange.Bounds q p ε P ∧
      (∀ u, ‖projectedLowerState f u‖ ≤ C₃*‖u‖) ∧
      (∀ k, ‖f.σ • f.turn k‖ ≤ C₃*‖k‖) ∧ |f.σ| ≤ C₃)
    (hg : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ Γg)
    (ha : ∀ i : Axis, ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) (fun z => -(t z * D (dy i) g z))) x‖ ≤ Γa)
    (hmetric : ∀ u v : State,
      |metric (q.U (affineClock t d₀ g x)) u v| ≤ A * (‖u‖*‖v‖)) :
    let F := affineClock t d₀ g
    let p := F x
    let d := q.data p
    let a := fun i : Axis => t x * D (dy i) g x
    let c := Top.c q p
    let Z := (Top.base q).Z (Top.entranceWordColumn q t d₀ g α) p
    let S := pulledScaledSize q F ε N m x
    let U := 5*P^2*S
    let B₀ := Products.cost N C₁ B * (ε⁻¹*S)
    let B₁ := (2:ℝ)^N * (Products.cost N C₂ B * (ε⁻¹*S))
    let V₀ := projectedLower q.e d (unpackValue (jet α (state q ∘ F) x)) +
      nonlinear α (valueProjection q.e d.V) (state q ∘ F) x
    let R := nativeRhs q ∘ F
    let β := α.erase none
    let L := fixedVMap d.V
    let E := fun i => g x • L (jet β (step (sideIndex i) R) x) +
      L (lowerClock g β (step (sideIndex i) R) x +
        lowerClock (fun z => -(t z * D (dy i) g z)) β (step none R) x) - a i • V₀
    let T := fun i => -(clockρ c a • c.C i) + c.d i • clockC c a
    let Ebound := fun i => m ^ (-(7/10 : ℝ)) * (U * ((|g x| * ‖L‖) * B₀)) +
      ‖L‖ * (m ^ (-(1/10 : ℝ)) * (U * ((2:ℝ)^N * ((Γg+Γa)*B₀)))) +
      |a i| * (m ^ (-(1/2 : ℝ)) * (U * (3*C₃*S)) +
        m ^ (-(1/10 : ℝ)) * (U * B₁))
    m ^ (2*power α) *
      |Top.A q p Z (-(clockρ c a • clockT c E) + clockC c a (clockd c E))| ≤
      A * ∑ i, ‖T i‖ * Ebound i := by
  intro F p d a c Z S U B₀ B₁ V₀ R β L E T Ebound
  have hlen := List.length_pos_of_mem hα
  have hJ₀ := hm.le.trans hJ.1
  have hcol : Top.entranceWordColumn q t d₀ g α p =
      StripNorm.column (pulledStateJet q F α x) := Top.entranceWordColumn_at q t d₀ g α x ht hi
  have hz := (scaled_word_Y_Z_test_bounds q F x α N m ε P hm he.le he₁ hJ₀ hJ.2 hlen hN hC.1).2
  have hZ : m ^ power α * (Real.sqrt (q.J p) * ‖Z‖) ≤ U := by
    change m ^ power α * (Real.sqrt (q.J p) *
      ‖(Top.c q p).Z (Top.entranceWordColumn q t d₀ g α p)‖) ≤ U
    rw [hcol, ← mul_assoc]
    exact hz
  have hU : 0 ≤ U := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hRhs (ω₁ : Word) (hω : 0 < ω₁.length) (hωN : ω₁.length ≤ N) :
      m ^ power ω₁ * (Real.sqrt (q.J p) * ‖jet ω₁ R x‖) ≤ B₀ :=
    entrance_weak_native_rhs q F x N m ε B C₁ K hm hm₁ he he₁ hJ₀ hJ.2
      hS.1 hS.2 hC₁ hB ω₁ hω hωN
  have hB₀ : 0 ≤ B₀ := by
    have hB' := zero_le_one.trans hB.one
    have hC' := hC₁.pos
    change 0 ≤ Products.cost N C₁ B * (ε⁻¹*S)
    unfold Products.cost S pulledScaledSize
    positivity
  have hlin := entrance_projected_lower_pair q F x e α N m ε C₃ ‖Z‖ U hm he he₁
    heq hJ.1 hJ.2 hlen hN hC₃ (norm_nonneg _) hU hR hZ hC.2
  have hnon := entrance_projected_nonlinear_pair q F x N m ε B C₂ ‖Z‖ U K hm hm₁ he he₁
    hJ.1 hJ.2 hS.1 hS.2 hC₂ hB α hp hN (norm_nonneg _) hU hZ
  have hbound (j : Axis) : m ^ (2*power α) * (‖Z‖ * ‖E j‖) ≤ Ebound j := by
    have hside := entrance_mixed_side_pair q t d₀ g x j α N m B₀ ‖Z‖ U
      hm hm₁ hJ.1 hα hp hN (norm_nonneg _) hU hZ hRhs
    have hhits := entrance_mixed_clock_hits_pair q t d₀ g x j α N m Γg Γa B₀ ‖Z‖ U
      hm hm₁ hJ.1 hα hp hN hΓg hΓa hB₀ (norm_nonneg _) hU hZ hg (ha j) hRhs
    exact mixed_component_pair m (power α) ‖Z‖ (a j) _ _ _ _ _ _ _ L _ hm
      (norm_nonneg _) hside hhits hlin hnon
  exact mixed_image_pair c a E (Top.A q p) Z m (power α) A hm hA Ebound hmetric hbound


end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.mixed_component_pair
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.mixed_image_pair

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_mixed_pair_all
