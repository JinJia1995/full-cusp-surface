import MHDFourCusp.EntranceGeometryTests
import MHDFourCusp.EntranceCentralSpatial

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis dy clockChange)
open Recovery.Product
open Divergence (dt)
open Geometric (Gₐ Gᵢ)
open scoped ContDiff

/-- The two state tests of the actual top-order flux are weak
measured columns. In the corrected transverse test the spacing
denominator is already accounted for in the top density. -/
theorem entrance_fine_test_norm
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L : ℝ} {K : Set Q}
    (hm : 0 < m) (hε : 0 < ε) (he : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (ha : 0 < α.length) (hN : α.length = N) (ht : t dt = 1)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x) :
    let F := affineClock t d₀ g
    let p := F x
    let H := entranceWordColumn q t d₀ g α p
    let S := Real.sqrt (L * StripNorm.testedCost M L) * pulledScaledSize q F ε N m x
    m ^ power α * (Real.sqrt (q.J p) * ‖((c q p).Z H, Corrected.B (c q p) H)‖) ≤ S := by
  intro F p H S
  let w := pulledStateJet q F α x
  let C := entranceWordColumn q t d₀ g α
  let c₀ := c q p
  let A₀ := A q p
  let b := pulledPositionJet q F α x
  let E := StripNorm.testedDensity N α.length c₀ A₀ 0 w b
  let T := StripNorm.testedCost M L
  have hvalid : q.Valid p := hv.self_of_nhds
  have hcol : H = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hi
  have hgauge (P : Q →L[ℝ] State) (h : ∀ᶠ y in 𝓝 x, q.e.ℓ (P (state q (F y))) = 0) :
      q.e.ℓ (P w) = 0 :=
    (jet_linear hf (q.e.ℓ.comp P) α).symm.trans
      ((jet_congr (g := fun _ => (0:ℝ)) h α).self_of_nhds.trans (jet_zero α))
  have hV : c₀.ℓ w.2.2.1 = 0 := hgauge residual (hv.mono fun _ h => h.base.residual)
  have hW (i : Axis) : c₀.ℓ (w.2.2.2 i) = 0 := by
    have hy : PressureRows.label (dy i) = 0 := by
      change Cartesian.e (some i.succ) (some 0) = 0
      simp [Cartesian.e]
    exact hgauge (transverseState i) (hv.mono fun _ h => (h.gauge (dy i)).self_of_nhds.trans hy)
  have hmetric (u : State) : ‖u‖^2 ≤ L * A₀ u u :=
    (hTest.form _ hK u).reverse
  have hnon (u : State) : 0 ≤ A₀ u u := ConeSpeed.metric_nonneg hvalid.ambient _
  have hcomp := SmallDensity.test_packed_raw hvalid hJ hε he hTest hK N α.length w b hV hW
  have hra : E ≤ T * pulledScaledRaw q F ε N α x := hcomp.forward
  have hJL : 0 ≤ L := zero_le_one.trans hTest.metric
  have hT : 0 ≤ T := zero_le_one.trans hcomp.one
  have hJ₀ : 0 ≤ c₀.J := hvalid.positive.le
  have hD : 0 ≤ pulledScaledDensity q F ε N m x :=
    Finset.sum_nonneg fun β _ => mul_nonneg (Real.rpow_nonneg hm.le _)
      ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ₀))
  have hshare : m ^ (2*power α) * pulledScaledRaw q F ε N α x ≤
      pulledScaledDensity q F ε N m x :=
    Finset.single_le_sum (f := fun β => m ^ (2*power β) * pulledScaledRaw q F ε N β x)
      (fun β _ => mul_nonneg (Real.rpow_nonneg hm.le _)
        ((StripNorm.base_nonneg _ _).trans (StripNorm.base_le _ _ hJ₀))) (positive_mem ha hN.le)
  have hE : c₀.J * (A₀ (c₀.Z H) (c₀.Z H) + ∑ i, A₀ (Corrected.B c₀ H i) (Corrected.B c₀ H i)) ≤ E := by
    rw [hcol]
    unfold E StripNorm.testedDensity StripNorm.testedPair
    simp only [StripNorm.testVector,StripNorm.transverseColumns,hN,if_true,mul_zero,zero_smul,sub_zero]
    have hg₀ := hnon (Gₐ c₀ (StripNorm.column w))
    have hgᵢ : 0 ≤ ∑ i, A₀ (Gᵢ c₀ (StripNorm.column w) i) (Gᵢ c₀ (StripNorm.column w) i) :=
      Finset.sum_nonneg fun i _ => hnon _
    linarith only [hg₀,hgᵢ,sq_nonneg ‖w.1‖,sq_nonneg b]
  have hmain (u : State) (hu : c₀.J * A₀ u u ≤ E) :
      m ^ power α * (Real.sqrt c₀.J * ‖u‖) ≤ S := by
    apply (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hm.le _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    change (m ^ power α * (Real.sqrt c₀.J * ‖u‖))^2 ≤
      (Real.sqrt (L*T) * Real.sqrt (pulledScaledDensity q F ε N m x))^2
    rw [mul_pow,mul_pow (Real.sqrt c₀.J),sq_weight hm.le,Real.sq_sqrt hJ₀,
      mul_pow,Real.sq_sqrt (mul_nonneg hJL hT),Real.sq_sqrt hD]
    have h0 := mul_le_mul_of_nonneg_left (hmetric u) hJ₀
    have h1 : c₀.J * ‖u‖^2 ≤ L * E := by
      rw [mul_left_comm] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left hu hJL)
    calc
      _ ≤ m ^ (2*power α) * (L*(T*pulledScaledRaw q F ε N α x)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hra hJL))
          (Real.rpow_nonneg hm.le _)
      _ = (L*T) * (m ^ (2*power α)*pulledScaledRaw q F ε N α x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hshare (mul_nonneg hJL hT)
  change m ^ power α * (Real.sqrt c₀.J * ‖(c₀.Z H, Corrected.B c₀ H)‖) ≤ S
  rw [← mul_assoc]
  have hcoef := mul_nonneg (Real.rpow_nonneg hm.le (power α)) (Real.sqrt_nonneg c₀.J)
  rw [Prod.norm_def, mul_max_of_nonneg _ _ hcoef, max_le_iff]
  constructor
  · rw [mul_assoc]
    exact hmain _ ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnon _)) hJ₀).trans hE)
  · have hh : ‖(m ^ power α * Real.sqrt c₀.J) • Corrected.B c₀ H‖ ≤ S := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
      intro i
      rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hcoef,mul_assoc]
      exact hmain _ ((mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (f := fun j => A₀ (Corrected.B c₀ H j) (Corrected.B c₀ H j))
          (fun _ _ => hnon _) (Finset.mem_univ _)).trans (le_add_of_nonneg_left (hnon _))) hJ₀).trans hE)
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hcoef] using hh

/-- The central spatial singleton in the actual signed top current.
The spacing loss here is strictly integrable; this term does not
alter the sharp compression multiplier. -/
theorem entrance_central_spatial_pair
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L K₁ G A₁ : ℝ} {K : Set Q}
    (hm : 0 < m) (hmin : m ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hα : none ∈ α) (hp : 1 ≤ power α) (hN : α.length = N) (ht : t dt = 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * PressureRows.D (dy i) g y) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g y))))
    (hD : ‖step none (operator e ∘ LowerMatrix.normalized ε ∘ state q ∘ affineClock t d₀ g) x‖ ≤ K₁)
    (hG : |g x| ≤ G) (hA₁ : 0 ≤ A₁)
    (hform : ∀ y z, |A q (affineClock t d₀ g x) y z| ≤ A₁ * (‖y‖ * ‖z‖)) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let ξ := spatialMask (jet (α.erase none) (gradient z) x)
    let err := g x • (α.count none • step none (entrancePressureOperator q t d₀ g) x ξ)
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let E := frozenFineTest (c q p) err
    let c₁ := (symbols e).coeff (LowerMatrix.normalized ε (z x))
    let C := (α.count none : ℝ) * G * ‖frozenFineCLM c₁‖ * ‖fine‖ * K₁
    let S := pulledScaledSize q F ε N m x
    m ^ (2*power α) * |2*A q p V.1 E.1 + ∑ i, 2*A q p (V.2 i) (E.2 i)| ≤
      m ^ (-(7/10 : ℝ)) * (6*A₁ * (Real.sqrt (L*StripNorm.testedCost M L) * S * (C*S))) := by
  intro F p z ξ err H V E c₁ C S
  let U := Real.sqrt (L*StripNorm.testedCost M L) * S
  have hℓ : 0 < α.length := by
    have hne : α ≠ [] := by intro hc; simp [hc] at hα
    exact List.length_pos_iff_ne_nil.mpr hne
  have hU : 0 ≤ U := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hv₁ := entrance_fine_test_norm q t d₀ g x α N m hm he heq hTest hK hℓ hN ht hJ hv hi hq
  have hc : c q p = SmallFrozen.scaleCoeff ε c₁ := by
    have hz : SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x)) = z x := by
      rcases z x with ⟨u,k,w⟩
      simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
    have he' := SmallFrozen.coeff_scale he.ne' hr.self_of_nhds
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z x))) =
      SmallFrozen.scaleCoeff ε c₁ at he'
    rw [hz, ← heq] at he'
    exact he'
  have hmain := entrance_central_spatial_fine_paid q e c₁ t d₀ g x α N m ε K₁ G ‖V‖ U
    hm hmin hJ he he₁ hα hp hN.le heq h hq hg hi.self_of_nhds.1 ha hr hD hG (norm_nonneg _) hU hv₁
  change _ * (‖V‖ * ‖frozenFineTest (SmallFrozen.scaleCoeff ε c₁) err‖) ≤ _ at hmain
  rw [← hc] at hmain
  have test (y z : State) (hy : ‖y‖ ≤ ‖V‖) (hz : ‖z‖ ≤ ‖E‖) :
      |2*A q p y z| ≤ 2 * (A₁ * (‖V‖ * ‖E‖)) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left ((hform y z).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hy hz (norm_nonneg _) (norm_nonneg _)) hA₁)) (by norm_num)
  have hs i := test (V.2 i) (E.2 i)
    ((norm_le_pi_norm V.2 i).trans (norm_snd_le V))
    ((norm_le_pi_norm E.2 i).trans (norm_snd_le E))
  have hsum := test V.1 E.1 (norm_fst_le _) (norm_fst_le _)
  have hpair : |2*A q p V.1 E.1 + ∑ i, 2*A q p (V.2 i) (E.2 i)| ≤
      6*A₁ * (‖V‖ * ‖E‖) := by
    rw [Fin.sum_univ_two]
    refine ((abs_add_le _ _).trans (add_le_add hsum ((abs_add_le _ _).trans (add_le_add (hs 0) (hs 1))))).trans_eq ?_
    ring
  calc
    _ ≤ m ^ (2*power α) * ((6*A₁) * (‖V‖ * ‖E‖)) :=
      mul_le_mul_of_nonneg_left hpair (Real.rpow_nonneg hm.le _)
    _ = 6*A₁ * (m ^ (2*power α) * (‖V‖ * ‖E‖)) := by ring
    _ ≤ 6*A₁ * (m ^ (-(7/10 : ℝ)) * (U * (C*S))) :=
      mul_le_mul_of_nonneg_left hmain (mul_nonneg (by norm_num) hA₁)
    _ = _ := by dsimp [U]; ring


end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_fine_test_norm

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_central_spatial_pair
