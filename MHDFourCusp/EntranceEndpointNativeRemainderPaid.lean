import MHDFourCusp.EntranceEndpointNonlinear
import MHDFourCusp.EntranceEndpointNativeRemainder
import MHDFourCusp.EntranceInteriorRoughGeometry
import MHDFourCusp.EntranceEndpointNativeSplit
import MHDFourCusp.EntranceTimeInterceptActual

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The remaining native endpoint terms in the actual fine state
current are subcritical. The geometric term is strongly measured;
the nonlinear term has the shorter-word gain. Both retain ε. -/
theorem entrance_endpoint_native_remainder_paid
    (e : Eigen) (N : ℕ) (U D₀ : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U) (hD : 1 ≤ D₀)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ Cg Cn : ℝ, 0 ≤ Cg ∧ 0 ≤ Cn ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (x : Point) (α : Word) (m ε M L G A₁ : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    0 < α.length → α.length = N → 1 ≤ power α → t dt = 1 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    ContDiffAt ℝ ∞ z x →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    SmallCoefficient.Low q p ε D₀ →
    |g x| ≤ G → 0 ≤ A₁ →
    (∀ y z, |A q p y z| ≤ A₁ * (‖y‖*‖z‖)) →
    let H := entranceWordColumn q t d₀ g α p
    let V := ((c q p).Z H, Corrected.B (c q p) H)
    let ξ := gradient (state q) p
    let D := fun y => forcing q.e y - operator q.e y ξ
    let X := g x • (frozenFineTest (c q p) (jet α (D ∘ z) x) -
      frozenFineTest (c q p) (leading q.e (z x) ξ (Frame.H (Fin 2) State (jet α z x))))
    let cN := (symbols e).coeff (zN x)
    let S := pulledScaledSize q F ε N m x
    let C := 6*A₁ * (Real.sqrt (L * StripNorm.testedCost M L) * S *
      (G * ε * ‖fineTestMap cN‖ * S))
    m ^ (2*power α) * |2*A q p V.1 X.1 + ∑ i, 2*A q p (V.2 i) (X.2 i)| ≤
      C * (m ^ (-(1/2 : ℝ))*Cg + m ^ (-(2/5 : ℝ))*Cn) := by
  have hU₀ := zero_le_one.trans hU
  have hD₀ := zero_le_one.trans hD
  obtain ⟨Cg,hCg,hgeo⟩ := endpoint_fixed_native_derivative_bound e hKC hrK D₀ hD₀
  obtain ⟨Cn,hCn,hnon⟩ := endpoint_native_nonlinear_uniform e N U D₀ hKC hU₀ hD₀ hrK
  refine ⟨Cg,Cn,hCg,hCn,?_⟩
  intro q t d₀ g x α m ε M L G A₁ F p z zN hm hmin hJ he he₁ heq hTest hK
    hα hN hp ht hv hi hz hr hLow hGrad hG hA₁ hform H V ξ D X cN S C
  let J := q.J p
  let wN := jet α zN x
  let ξN := SmallFrozen.normalizedGrad ε ξ
  let DN := fun y => forcing e y - operator e y ξN
  let Rg := fderiv ℝ DN (zN x) (wN - Frame.πH (Fin 2) State wN)
  let Rn := nonlinear α DN zN x
  let E := fineTestMap cN
  let E₁ := g x • ((ε*ε) • E Rg)
  let E₂ := g x • ((ε*ε) • E Rn)
  let Z := Real.sqrt (L * StripNorm.testedCost M L) * S
  let T := S / (ε * Real.sqrt J)
  let W := G * ε * ‖E‖ * S
  have hJp : 0 < J := hm.trans_le hmin
  have hm₁ := hmin.trans hJ
  have hG₀ := (abs_nonneg _).trans hG
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hZ₀ : 0 ≤ Z := mul_nonneg (Real.sqrt_nonneg _) hS₀
  have hT₀ : 0 ≤ T := div_nonneg hS₀ (mul_nonneg he.le (Real.sqrt_nonneg _))
  have hξN : ‖ξN‖ ≤ D₀ :=
    (pi_norm_le_iff_of_nonneg hD₀).mpr (SmallFrozen.normalized_grad_bound he hD₀ hGrad)
  have hs := normalized_state_tame q F x N m ε U hm hmin hJ he he₁ hU hz hLow
  have hg := normalized_geometry_budget q F x α N m ε hm hJp.le hJ he he₁ hα hN.le hz
  have hlin := hgeo _ hK ξN hξN
  have hsz : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hnonl := hnon zN x ξN α m T hm hm₁ hT₀ hsz hK hs hξN hN.le hp
  have hX : X = E₁+E₂ := by
    change g x • (frozenFineTest (c q p) (jet α (D ∘ z) x) -
      frozenFineTest (c q p) (leading q.e (z x) ξ (Frame.H (Fin 2) State (jet α z x)))) = _
    rw [entrance_endpoint_native_remainder_exact q e F x α ε he.ne' heq
      (List.length_pos_iff_ne_nil.mp hα) hz hr]
    change g x • ((ε*ε) • frozenFineTest cN (Rg+Rn)) = _
    simp only [← fineTestMap_apply,map_add,smul_add,E,E₁,E₂]
  have hNorm (R : Rows) : ‖g x • ((ε*ε) • E R)‖ ≤
      G * (ε*ε) * ‖E‖ * ‖R‖ := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he.le he.le)]
    calc
      _ ≤ G * ((ε*ε)*(‖E‖*‖R‖)) :=
        mul_le_mul hG (mul_le_mul_of_nonneg_left (E.le_opNorm R) (mul_nonneg he.le he.le))
          (by positivity) hG₀
      _ = _ := by ring
  have hRg : ‖Rg‖ ≤ Cg * ‖wN - Frame.πH (Fin 2) State wN‖ :=
    ((fderiv ℝ DN (zN x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hlin (norm_nonneg _))
  have hE₁ : m ^ power α * ‖E₁‖ ≤ W*Cg := by
    have hb := (hNorm Rg).trans (mul_le_mul_of_nonneg_left hRg (by positivity))
    calc
      _ ≤ m ^ power α * (G*(ε*ε)*‖E‖*(Cg*‖wN-Frame.πH (Fin 2) State wN‖)) :=
        mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hm.le _)
      _ = (G*ε*‖E‖*Cg) * (m ^ power α * (ε * ‖wN-Frame.πH (Fin 2) State wN‖)) := by ring
      _ ≤ (G*ε*‖E‖*Cg)*S := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by dsimp only [W]; ring
  have hTS : Real.sqrt J * ((ε*ε)*T) = ε*S := by
    dsimp only [T]
    have hJne := (Real.sqrt_pos_of_pos hJp).ne'
    field_simp [he.ne',hJne] <;> ring
  have hE₂ : m ^ (power α-3/5) * (Real.sqrt J*‖E₂‖) ≤ W*Cn := by
    have hh := hNorm Rn
    calc
      _ ≤ m ^ (power α-3/5) * (Real.sqrt J*(G*(ε*ε)*‖E‖*‖Rn‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
          (Real.rpow_nonneg hm.le _)
      _ = (G*‖E‖*(Real.sqrt J*(ε*ε))) * (m ^ (power α-3/5)*‖Rn‖) := by ring
      _ ≤ (G*‖E‖*(Real.sqrt J*(ε*ε))) * (Cn*T) :=
        mul_le_mul_of_nonneg_left hnonl (by positivity)
      _ = (G*‖E‖*Cn) * (Real.sqrt J*((ε*ε)*T)) := by ring
      _ = _ := by rw [hTS]; dsimp only [W]; ring
  have hV := entrance_fine_test_norm q t d₀ g x α N m hm he heq hTest hK hα hN ht hJ hv hi hz
  change m ^ power α * (Real.sqrt J*‖V‖) ≤ Z at hV
  have hpair₁ : m ^ (2*power α) * (‖V‖*‖E₁‖) ≤ m ^ (-(1/2 : ℝ)) * (Z*(W*Cg)) := by
    have hh := spacing_strong_weak_shift (s := 0) hm hmin (norm_nonneg E₁) (norm_nonneg V)
      hZ₀ hE₁ (by simpa using hV)
    simpa only [zero_sub,mul_comm (‖E₁‖) (‖V‖),mul_comm (W*Cg) Z] using hh
  have hpair₂ : m ^ (2*power α) * (‖V‖*‖E₂‖) ≤ m ^ (-(2/5 : ℝ)) * (Z*(W*Cn)) := by
    convert weak_pair_shift (t := (3/5 : ℝ)) hm hmin (norm_nonneg V) (norm_nonneg E₂) hZ₀ hV hE₂ using 2 <;> norm_num
  have hpair : m ^ (2*power α) * (‖V‖*‖X‖) ≤
      m ^ (-(1/2 : ℝ)) * (Z*(W*Cg)) + m ^ (-(2/5 : ℝ)) * (Z*(W*Cn)) := by
    rw [hX]
    calc
      _ ≤ m ^ (2*power α) * (‖V‖*(‖E₁‖+‖E₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
          (Real.rpow_nonneg hm.le _)
      _ = m ^ (2*power α) * (‖V‖*‖E₁‖) + m ^ (2*power α) * (‖V‖*‖E₂‖) := by ring
      _ ≤ _ := add_le_add hpair₁ hpair₂
  calc
    _ ≤ m ^ (2*power α) * ((6*A₁)*(‖V‖*‖X‖)) :=
      mul_le_mul_of_nonneg_left (fine_pair_abs_le (A q p) V X A₁ hA₁ hform)
        (Real.rpow_nonneg hm.le _)
    _ = (6*A₁) * (m ^ (2*power α) * (‖V‖*‖X‖)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpair (by positivity)).trans_eq (by dsimp only [C,Z,W,E]; ring)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_endpoint_native_remainder_paid
