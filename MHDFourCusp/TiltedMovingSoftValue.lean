import MHDFourCusp.TiltedPrimalPaidUniform
import MHDFourCusp.TiltedMovingSoftTame

/-!
# The value and its time derivative without the top correction
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Top (ClockProfiles lowerLapse lowerLapse_derivative)
open Top.LowerMaterial
open Top.Joint.Higher (plainRaw plainSize plainDensity plain_geometry_and_state)
open scoped ContDiff

private theorem primal_pair_sq_at (ε : ℝ) (w : Q) (p : ℝ) :
    ‖(w.1,p)‖^2 ≤ StripNorm.base (SmallDensity.scaled ε w) p := by
  have ha := Equivalence.sq_nonnegative (SmallDensity.scaled ε w).2.1.2
  rw [Prod.norm_def,Real.norm_eq_abs]
  change max ‖w.1‖ |p| ^ 2 ≤ ‖w.1‖^2 + p^2 +
    (SmallDensity.scaled ε w).2.1.1^2 + Equivalence.sq (SmallDensity.scaled ε w).2.1.2
  rcases le_total ‖w.1‖ |p| with h | h
  · rw [max_eq_right h,sq_abs]
    linarith only [sq_nonneg ‖w.1‖,sq_nonneg (SmallDensity.scaled ε w).2.1.1,ha]
  · rw [max_eq_left h]
    linarith only [sq_nonneg p,sq_nonneg (SmallDensity.scaled ε w).2.1.1,ha]

theorem primal_jet_size_at (q : Chart) (F : Point → Point) (x : Point)
    (α : Word) (N : ℕ) (ε m : ℝ)
    (hm : 0 < m) (hJ : 0 ≤ q.J (F x)) (ha : 0 < α.length) (hn : α.length ≤ N)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hΦ : ContDiffAt ℝ ∞ (q.Φ ∘ F) x) :
    m ^ power α * ‖jet α (nativeValue q ∘ F) x‖ ≤ plainSize q F ε N m x := by
  have hterm := Finset.single_le_sum
    (f := fun β => m^(2 * power β) * plainRaw q F ε N β x)
    (fun β _ => mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ)))
    (positive_mem ha hn)
  have hsq : (m ^ power α * ‖jet α (nativeValue q ∘ F) x‖)^2 ≤
      plainDensity q F ε N m x := by
    rw [mul_pow,sq_weight hm.le,primal_jet_pair hz hΦ]
    exact (mul_le_mul_of_nonneg_left ((primal_pair_sq_at ε _ _).trans
      (StripNorm.base_le _ _ hJ)) (Real.rpow_nonneg hm.le _)).trans hterm
  exact (Real.le_sqrt (mul_nonneg (Real.rpow_nonneg hm.le _) (norm_nonneg _))
    ((sq_nonneg _).trans hsq)).mpr hsq

theorem primal_zero_source_at (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (N : ℕ) (ε m : ℝ)
    (hN : 0 < N) (hm : 0 < m) (hJ : 0 ≤ q.J (affineClock t d₀ g x))
    (ht : t dt = 1) (hy : t (dy 0) = 0)
    (hv : q.Valid (affineClock t d₀ g x))
    (hc : ContinuousAt (affineClock t d₀ g) x)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hΦ : ContDiffAt ℝ ∞ (q.Φ ∘ affineClock t d₀ g) x) :
    let F := affineClock t d₀ g
    |g x| * ‖nativeRhs q (F x)‖ ≤ plainSize q F ε N m x := by
  intro F
  have ht₀ : jet [none] (nativeValue q ∘ F) x = g x • nativeRhs q (F x) :=
    (actual_affine_clock_value_germs q t d₀ g x 0 ht hy hc hv hg).1.self_of_nhds
  have hp : power [none] = 0 := by
    rw [power_eq,max_eq_left]
    have hd := degree_hi [none]
    norm_num at hd
    linarith
  have hh := primal_jet_size_at q F x [none] N ε m hm hJ (by simp) hN hz hΦ
  rwa [hp,Real.rpow_zero,one_mul,ht₀,norm_smul,Real.norm_eq_abs] at hh

theorem primal_native_rate_at (q : Chart) (F : Point → Point) (x : Point)
    (e : Eigen) (K : Set Q) (N : ℕ) (m ε U C : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hmin : 0 < q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hU : 1 ≤ U) (hqe : q.e = e.scaled ε)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hk : LowerMatrix.normalized ε (state q (F x)) ∈ K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hC : Composition N N K U C (ValueRate.rhs (symbols e)))
    (hLow : ∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) :
    ContDiffAt ℝ ∞ (nativeRhs q ∘ F) x ∧
    ∀ β : Word, 0 < β.length → β.length ≤ N →
      m ^ power β * (Real.sqrt (q.J (F x)) * ‖jet β (nativeRhs q ∘ F) x‖) ≤
        C / ε * plainSize q F ε N m x := by
  let z := LowerMatrix.normalized ε ∘ state q ∘ F
  let R := ValueRate.rhs (symbols e) ∘ z
  let r := Real.sqrt (q.J (F x))
  let S := plainSize q F ε N m x
  have hj := hmin
  have hp : 0 < r := Real.sqrt_pos_of_pos hj
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  have hn : ContDiffAt ℝ ∞ z x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hR : ContDiffAt ℝ ∞ R x := (ValueRate.rhs_smooth (hr (z x) hk)).comp x hn
  have hT := plain_weak_tame q F x N m ε U hm hmin hJ he he₁ hU hz hLow
  rw [primal_native_normalized q F e ε he.ne' hqe]
  refine ⟨(primalPairScale ε).contDiff.contDiffAt.comp x hR,?_⟩
  intro β hβ hnβ
  have hb := (hC hm hm₁ (div_nonneg hs (mul_nonneg he.le hp.le))
    hn hk hT β hnβ hnβ).high hβ
  change m ^ power β * (r * ‖jet β (fun y => primalPairScale ε (R y)) x‖) ≤ C / ε * S
  rw [jet_linear hR (primalPairScale ε)]
  calc
    _ ≤ m ^ power β * (r * ‖jet β R x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (primal_pair_contraction ε he.le he₁ _) hp.le) (Real.rpow_nonneg hm.le _)
    _ = r * (m ^ power β * ‖jet β R x‖) := by ring
    _ ≤ r * (C * (S / (ε * r))) := mul_le_mul_of_nonneg_left hb hp.le
    _ = C / ε * S := by field_simp <;> ring

theorem primal_source_size_at
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (α : Word) (N : ℕ) (m ε Γ B : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hmin : 0 < q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1) (hΓ : 0 ≤ Γ) (hB : 0 ≤ B)
    (ha : 0 < α.length) (hn : α.length ≤ N) (ht : t dt = 1) (hy : t (dy 0) = 0)
    (hq : Smooth q (affineClock t d₀ g x))
    (hgn : g x ≠ 0) (hg₀ : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgs : ContDiffAt ℝ ∞ g x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ affineClock t d₀ g) x)
    (hΓg : ∀ β : Word, 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := State × ℝ) g) x‖ ≤ Γ)
    (hRB : ∀ β : Word, 0 < β.length → β.length ≤ N →
      m ^ power β * (Real.sqrt (q.J (affineClock t d₀ g x)) *
        ‖jet β (nativeRhs q ∘ affineClock t d₀ g) x‖) ≤
          B * plainSize q (affineClock t d₀ g) ε N m x) :
    let F := affineClock t d₀ g
    m ^ power α * (Real.sqrt (q.J (F x)) * ‖step none (jet α (nativeValue q ∘ F)) x‖) ≤
      primalRateCost N B (g x) Γ * plainSize q F ε N m x := by
  intro F
  let S := plainSize q F ε N m x
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hF : ContDiffAt ℝ ∞ F x :=
    (contDiffAt_id.add ((t.contDiff.contDiffAt.mul
      (hgs.sub contDiffAt_const)).smul contDiffAt_const)).add contDiffAt_const
  have hz := hq.packed.comp x hF
  have hΦ := hq.graph.comp x hF
  have hP : ContDiffAt ℝ ∞ (nativeValue q ∘ F) x := hz.fst.prodMk hΦ
  have hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y ∧ D dt g y = 0 :=
    (((hgs.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl).and hg₀
  have hJ₀ := hmin.le
  have hz₀ := primal_zero_source_at q t d₀ g x N ε m (ha.trans_le hn) hm hJ₀ ht hy hq.valid
    hF.continuousAt hg hz hΦ
  have hr : ‖(nativeRhs q ∘ F) x‖ ≤ |g x|⁻¹ * S := by
    rw [le_inv_mul_iff₀ (abs_pos.mpr hgn)]
    exact hz₀
  have hh := entrance_primal_source_weak q t d₀ g x α N m Γ (B*S)
    hm hm₁ hΓ (mul_nonneg hB hS) hJ₀ hJ hn ht hy hq.valid hF.continuousAt
    hg hgs hP hR hΓg hRB ha
  refine hh.trans ?_
  calc
    _ ≤ |g x| * (B*S) + (2:ℝ)^N * (Γ * (B*S + |g x|⁻¹ * S)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) hΓ) (by positivity))
    _ = primalRateCost N B (g x) Γ * S := by unfold primalRateCost; ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.primal_jet_size_at
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.primal_native_rate_at
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.primal_source_size_at
