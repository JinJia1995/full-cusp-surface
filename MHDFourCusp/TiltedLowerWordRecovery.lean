import MHDFourCusp.TiltedLowerNonJ
import MHDFourCusp.TiltedLowerPackedComparison
import MHDFourCusp.EntranceEndpointNativeRemainder
import MHDFourCusp.SmallCoefficient
/-!
# Recovering a lower word in the physical pressure unit

The full spatial comparison includes the geometric mass. Its coefficient
cannot be used unchanged on a nonintegrable term. Keep the unweighted
lower time form for the residual part and the strong geometric norm for
the rest. Only the latter part will lose a half power of spacing.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen D Axis dy db clockChange)
open Recovery.Product
open Divergence (dt)
open scoped ContDiff

def lowerWordCost (M L : ℝ) : ℝ :=
  Real.sqrt ((2*M+1)*M*(2*M+1)*(16*L+2))

private theorem lower_scaled_word_bound (w : Q) (b : SmallFrozen.Coeff) (M L T : ℝ)
    (hD : 1 ≤ (2*M+1)*M*(2*M+1)) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hZY : ‖b.Z (StripNorm.column w)‖^2 + Equivalence.sq (b.Y (StripNorm.column w)) ≤
      16 * L * T)
    (hLow : ‖w.2.2.1‖^2 + Equivalence.sq w.2.2.2 + Equivalence.sq w.2.1.2 ≤
      (2*M+1)*M*(2*M+1)*(‖b.Z (StripNorm.column w)‖^2 +
        Equivalence.sq (b.Y (StripNorm.column w)) + Equivalence.sq w.2.1.2)) :
    ‖w‖ ≤ lowerWordCost M L * (Real.sqrt T + ‖w - Frame.πH (Fin 2) State w‖) := by
  let D := (2*M+1)*M*(2*M+1)
  let B := lowerWordCost M L
  let Δ := ‖w - Frame.πH (Fin 2) State w‖
  let r := Real.sqrt T + Δ
  have hB₀ : 0 ≤ B := Real.sqrt_nonneg _
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hΔ : 0 ≤ Δ := norm_nonneg _
  have hr₀ : 0 ≤ r := add_nonneg (Real.sqrt_nonneg _) hΔ
  have hr : Δ ≤ r := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hTr : T ≤ r^2 := by
    rw [← Real.sq_sqrt hT]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right hΔ) 2
  have hB : 1 ≤ B := by
    have h1 : 1 ≤ D*(16*L+2) :=
      one_le_mul_of_one_le_of_one_le hD (by linarith only [hL])
    exact Real.one_le_sqrt.mpr h1
  have hBsq : B^2 = D*(16*L+2) := Real.sq_sqrt (mul_nonneg hD₀ (by positivity))
  have h1 : ‖w.1‖ ≤ Δ := by
    unfold Δ
    rw [Frame.complement]
    exact norm_fst_le (w.1, w.2.1, (0:H))
  have h2 : ‖w.2.1‖ ≤ Δ := by
    unfold Δ
    rw [Frame.complement]
    exact (norm_fst_le (w.2.1,(0:H))).trans (norm_snd_le (w.1, w.2.1, (0:H)))
  have hK : Equivalence.sq w.2.1.2 ≤ 2 * r^2 := by
    have h (i : Fin 2) : ‖w.2.1.2 i‖^2 ≤ r^2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm w.2.1.2 i).trans
        ((norm_snd_le w.2.1).trans (h2.trans hr))) 2
    rw [Equivalence.sq,Fin.sum_univ_two,two_mul]
    exact add_le_add (h 0) (h 1)
  have hstate : ‖w.2.2‖ ≤ B * r := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB₀ hr₀)).mp
    rw [mul_pow,hBsq]
    calc
      _ ≤ ‖w.2.2.1‖^2 + Equivalence.sq w.2.2.2 :=
        (StripNorm.pair_sq w.2.2).trans (add_le_add le_rfl (StripNorm.array_sq _))
      _ ≤ ‖w.2.2.1‖^2 + Equivalence.sq w.2.2.2 + Equivalence.sq w.2.1.2 :=
        le_add_of_nonneg_right (Equivalence.sq_nonnegative _)
      _ ≤ D*(16*L*r^2 + 2*r^2) :=
        hLow.trans (mul_le_mul_of_nonneg_left (add_le_add
          (hZY.trans (mul_le_mul_of_nonneg_left hTr (by positivity))) hK) hD₀)
      _ = _ := by ring
  have hgeo : Δ ≤ B*r := hr.trans (le_mul_of_one_le_left hr₀ hB)
  simp only [Prod.norm_def]
  exact max_le (h1.trans hgeo) (max_le (h2.trans hgeo) hstate)

/-- Convert the projection estimate from the fixed normalization to
the physical metric. Both changes of scale in R ⊗ ℓ cancel exactly. -/
theorem entrance_lower_projection {q : Chart} {p : Point} {e : Eigen}
    {ε M L : ℝ} {K : Set Q} (he : 0 < ε) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q p) ∈ K)
    (hj : 0 ≤ q.J p) (hJ : q.J p ≤ 1) (w : State) :
    PressureEnergy.size (q.U p) ((c q p).P w) ≤
      Real.sqrt (L^2*M) * PressureEnergy.size (q.U p) w := by
  let z := LowerMatrix.normalized ε (state q p)
  let b := (symbols e).coeff z
  obtain ⟨δ,_,hδ⟩ := hTest.estimates
  have hb : Equivalence.Bounds b δ M := (hδ z hK hj hJ).1
  have hP : (c q p).P = b.P := by
    rw [SmallDensity.chart_coeff he.ne' heq (hTest.regular z hK)]
    apply ContinuousLinearMap.ext
    intro v
    change v - (ε⁻¹*b.ℓ v) • (ε • b.R) = v - b.ℓ v • b.R
    rw [smul_smul, mul_right_comm, inv_mul_cancel₀ he.ne', one_mul]
  have hL : 0 ≤ L := zero_le_one.trans hTest.metric
  have hM : 0 ≤ M := zero_le_one.trans hTest.major
  have hsize : metric (q.U p) (b.P w) (b.P w) ≤ L^2*M*metric (q.U p) w w := by
    calc
      _ ≤ L * ‖b.P w‖^2 := (hTest.form z hK (b.P w)).forward
      _ ≤ L * (M * ‖w‖^2) :=
        mul_le_mul_of_nonneg_left (Equivalence.op_sq hb.projection w) hL
      _ ≤ L * (M * (L * metric (q.U p) w w)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hTest.form z hK w).reverse hM) hL
      _ = _ := by ring
  rw [hP, PressureEnergy.size, PressureEnergy.size, ← Real.sqrt_mul (by positivity : 0 ≤ L^2*M)]
  exact Real.sqrt_le_sqrt hsize

/-- The constant depends only on the normalized column and metric
comparisons. No lower spacing cutoff enters this estimate. -/
theorem entrance_lower_word_recovery
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L : ℝ} {K : Set Q}
    (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hα : 0 < α.length) (hN : α.length ≤ N) (ht : t dt = 1)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    let a := lowerClockSlope t g x
    let T := lowerTiltedMass G W p a
    let S := pulledScaledSize q F ε N m x
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    0 ≤ T ∧
    m ^ power α * ‖(jet α z x).2.2‖ ≤
      lowerWordCost M L * (m ^ power α * Real.sqrt T + S) ∧
    m ^ power α * (ε * ‖jet α zN x‖) ≤
      lowerWordCost M L * (m ^ power α * Real.sqrt T + S) := by
  intro F p z zN G W f a T S hs ha hd hmult
  let w := jet α z x
  let ws := SmallDensity.scaled ε w
  let u := StripNorm.column ws
  let b := (symbols e).coeff (zN x)
  let Δ := ‖ws - Frame.πH (Fin 2) State ws‖
  let r := m ^ power α
  let D₀ := (2*M+1)*M*(2*M+1)
  have hr : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hΔ : 0 ≤ Δ := norm_nonneg _
  have hL : 1 ≤ L := hTest.metric
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hvp : q.Valid p := hv.self_of_nhds
  have hj : 0 < q.J p := hvp.positive
  have hc : c q p = SmallFrozen.scaleCoeff ε b :=
    SmallDensity.chart_coeff he.ne' heq (hTest.regular (zN x) hK)
  have hcol : W p = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hi
  have huV : b.ℓ u.v = 0 := by
    have hC : ∀ᶠ y in 𝓝 x, q.e.ℓ (residual (z y)) = 0 :=
      hv.mono fun _ hy => hy.base.residual
    have hzero : (c q p).ℓ u.v = 0 :=
      (jet_linear hz (q.e.ℓ.comp residual) α).symm.trans
        ((jet_congr (g := fun _ => (0:ℝ)) hC α).self_of_nhds.trans (jet_zero α))
    rw [hc] at hzero
    change ε⁻¹ * b.ℓ u.v = 0 at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero he.ne')
  obtain ⟨δ,hδ,hbounds⟩ := hTest.estimates
  obtain ⟨hb,hl⟩ := hbounds (zN x) hK hj.le hJ
  have hLow := Equivalence.equivlow (u := u) hb hδ hl huV
  have hD : 1 ≤ D₀ := hLow.one
  have htime : (1/16 : ℝ) * (A q p (b.Z u) (b.Z u) +
      ∑ i, A q p (b.Y u i) (b.Y u i)) ≤ T := by
    have hw := lowerTiltedMass_coercive G W p a hvp.ambient hmult hs hd ha
    change (1/16 : ℝ) * (A q p ((c q p).Z (W p)) ((c q p).Z (W p)) +
      ∑ i, A q p ((c q p).Y (W p) i) ((c q p).Y (W p) i)) ≤ T at hw
    rw [hcol,hc,SmallDensity.Z_eq,SmallDensity.Y_eq] at hw
    exact hw
  have hnormA (v : State) : ‖v‖^2 ≤ L * A q p v v :=
    (hTest.form _ hK v).reverse
  have hT : 0 ≤ T := le_trans (mul_nonneg (by norm_num)
    (add_nonneg (ConeSpeed.metric_nonneg hvp.ambient _)
      (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg hvp.ambient _))) htime
  have hZY : ‖b.Z u‖^2 + Equivalence.sq (b.Y u) ≤ 16 * L * T := by
    calc
      _ ≤ L * (A q p (b.Z u) (b.Z u) +
          ∑ i, A q p (b.Y u i) (b.Y u i)) := by
        rw [mul_add,Finset.mul_sum]
        exact add_le_add (hnormA _) (Finset.sum_le_sum fun _ _ => hnormA _)
      _ ≤ L*(16*T) := mul_le_mul_of_nonneg_left (by linarith only [htime]) hL₀
      _ = _ := by ring
  have hfull : ‖ws‖ ≤ lowerWordCost M L * (Real.sqrt T + Δ) :=
    lower_scaled_word_bound ws b M L T hD hL₀ hT hZY hLow.reverse
  have hwg : r*Δ ≤ S :=
    (pulled_scaled_geometry_and_state q F ε x hm hj.le hJ hα hN).1
  have hbudget : r * ‖ws‖ ≤ lowerWordCost M L * (r * Real.sqrt T + S) := by
    calc
      _ ≤ r * (lowerWordCost M L * (Real.sqrt T + Δ)) :=
        mul_le_mul_of_nonneg_left hfull hr
      _ = lowerWordCost M L * (r * Real.sqrt T + r*Δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hwg) (Real.sqrt_nonneg _)
  refine ⟨hT, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left
      ((norm_snd_le ws.2).trans (norm_snd_le ws)) hr).trans hbudget
  · have hunit : (LowerMatrix.normalized ε ∘ z) = fun y => (ε⁻¹ • inputUnits ε) (z y) :=
      funext fun y => normalized_inputUnits ε he.ne' (z y)
    have hwN : jet α zN x = LowerMatrix.normalized ε w := by
      change jet α (LowerMatrix.normalized ε ∘ z) x = _
      rw [hunit,jet_linear hz (ε⁻¹ • inputUnits ε),← normalized_inputUnits ε he.ne']
    have hsmall : ε * ‖jet α zN x‖ ≤ ‖ws‖ := by
      have hu : ε * ‖jet α zN x‖ = ‖ε • jet α zN x‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
      rw [hu,hwN]
      change ‖ε • (w.1,w.2.1,ε⁻¹ • w.2.2)‖ ≤ ‖(w.1,ε • w.2.1,w.2.2)‖
      rw [Prod.smul_mk,Prod.smul_mk,smul_inv_smul₀ he.ne']
      simp only [Prod.norm_def]
      apply max_le_max _ le_rfl
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
      exact mul_le_of_le_one_left (norm_nonneg _) he₁
    exact (mul_le_mul_of_nonneg_left hsmall hr).trans hbudget

/-- The sum contains only positive orders strictly below N. It is
unweighted in J. We keep its coefficient when applying Young's inequality. -/
def lowerWordMass (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ) : ℝ :=
  let G := PressureEnergy.Solution.graph q cut ν
  let p := affineClock t d₀ g x
  let a := lowerClockSlope t g x
  ∑ β ∈ Hierarchy.lower N, (m ^ power β *
    Real.sqrt (lowerTiltedMass G (entranceWordColumn q t d₀ g β) p a))^2

/-- Even when the exponent vanishes, all positive words through order
N-1 are controlled in the same unit. The high bound used in the chain
rule has no inverse spacing. -/
theorem entrance_lower_state_tame
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L U : ℝ} {K : Set Q}
    (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hU : 1 ≤ U) (ht : t dt = 1)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x) :
    let F := affineClock t d₀ g
    let p := F x
    let zN := LowerMatrix.normalized ε ∘ state q ∘ F
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let a := lowerClockSlope t g x
    let H₀ := lowerWordMass q t d₀ g cut ν x N m
    let S := pulledScaledSize q F ε N m x
    let B := lowerWordCost M L * (Real.sqrt H₀ + S)
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    Tame (N-1) m (B/ε) U zN x := by
  intro F p zN G f a H₀ S B hs ha hd hmult hLow β hβ
  refine ⟨fun h => hLow β (by omega) (by omega),?_⟩
  intro hβ₀
  let T := lowerTiltedMass G (entranceWordColumn q t d₀ g β) p a
  have hmem : β ∈ Hierarchy.lower N :=
    Finset.mem_erase.mpr ⟨List.ne_nil_of_length_pos hβ₀,StripNorm.mem_lowWords.mpr (by omega)⟩
  have hsq : (m ^ power β * Real.sqrt T)^2 ≤ H₀ := by
    unfold H₀ lowerWordMass
    exact Finset.single_le_sum (f := fun γ => (m ^ power γ * Real.sqrt
      (lowerTiltedMass G (entranceWordColumn q t d₀ g γ) p a))^2)
      (fun _ _ => sq_nonneg _) hmem
  have hr : m ^ power β * Real.sqrt T ≤ Real.sqrt H₀ :=
    Real.le_sqrt_of_sq_le hsq
  have hC : 0 ≤ lowerWordCost M L := Real.sqrt_nonneg _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hB : 0 ≤ B := mul_nonneg hC (add_nonneg (Real.sqrt_nonneg _) hS)
  have hword : m ^ power β * (ε * ‖jet β zN x‖) ≤
      lowerWordCost M L * (m ^ power β * Real.sqrt T + S) :=
    (entrance_lower_word_recovery q t d₀ g cut ν x β N m hm he he₁ heq hTest hK hβ₀
      (by omega) ht hJ hv hi hz hs ha hd hmult).2.2
  apply le_trans _ (le_mul_of_one_le_left (div_nonneg hB he.le) hU)
  apply (le_div_iff₀ he).mpr
  rw [mul_assoc,mul_comm _ ε]
  exact hword.trans (mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) hC)


/-- Transfer the first two orders of the actual cut drift back to the
physical coordinates. At the entrance only the time column is rescaled.
For a side column subtract the current tilt times the physical time
column. The two bounds obtained here are the inputs of
SmallCoefficient.Jet.change. -/
theorem entrance_lower_physical_change
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x₀ x : Point) {ε D₀ H₀ : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hD : 0 ≤ D₀) (hH : 0 ≤ H₀)
    (hsmall : (2 + H₀*(D₀+2))*ε^3 ≤ 1)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (ht₀ : t x₀ = 0) (hg₀ : g x₀ = g x) (hgpos : 1/2 ≤ g x)
    (hg : ∀ y ∈ ({x₀,x} : Set Point), DifferentiableAt ℝ g y ∧
      D dt g y = 0 ∧ D db g y = 0)
    (hsl : ∀ i : Axis, |t x * D (dy i) g x| ≤ H₀*ε^5) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    q.Valid (F x₀) → q.Valid (F x) →
    SmallCoefficient.Low q (F x₀) ε D₀ →
    (∀ β : Word, β.length ≤ 1 → ‖jet β z x - jet β z x₀‖ ≤ ε^5) →
    ‖state q (F x) - state q (F x₀)‖ ≤ ε^2 ∧
      ∀ j, ‖gradient (state q) (F x) j - gradient (state q) (F x₀) j‖ ≤ ε^2 := by
  intro F z hv₀ hv hLow hdrift
  let ξ := gradient z
  let η := fun y => gradient (state q) (F y)
  have hgn : 0 < g x := lt_of_lt_of_le (by norm_num) hgpos
  have hgn₀ : 0 < g x₀ := hg₀.symm ▸ hgn
  have hgt := hg x (by simp)
  have hgt₀ := hg x₀ (by simp)
  have hp (i : Axis) := PressureRows.entrance_clock_native_gradient t dt db (dy i) d₀ g x
    (state q) z ht hb (hy i) hgt.1 hgt.2.1 hgt.2.2 hgn.ne' (state_diff hv) EventuallyEq.rfl
  have hp₀ (i : Axis) := PressureRows.entrance_clock_native_gradient t dt db (dy i) d₀ g x₀
    (state q) z ht hb (hy i) hgt₀.1 hgt₀.2.1 hgt₀.2.2 hgn₀.ne' (state_diff hv₀) EventuallyEq.rfl
  have hξ (j : Index) : ‖ξ x j - ξ x₀ j‖ ≤ ε^5 := hdrift [j] (by simp)
  have ht₁ : η x none = (g x)⁻¹ • ξ x none := (hp 0).1
  have ht₂ : η x₀ none = (g x)⁻¹ • ξ x₀ none := by
    rw [← hg₀]
    exact (hp₀ 0).1
  have htime : ‖η x none - η x₀ none‖ ≤ 2*ε^5 := by
    rw [ht₁,ht₂,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hgn)]
    have hinv : (g x)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ hgn]
      linarith only [hgpos]
    exact mul_le_mul hinv (hξ none) (norm_nonneg _) (by norm_num)
  have hdt₀ : ‖η x₀ none‖ ≤ D₀ := by
    have hDε : D₀*ε ≤ D₀ := mul_le_of_le_one_right hD he₁
    have hDε₂ : D₀*ε^2 ≤ D₀ := mul_le_of_le_one_right hD (pow_le_one₀ he.le he₁)
    rw [Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs]
    exact ⟨(hLow.physical none).trans hDε,
      ⟨(hLow.other none (by nofun)).trans hDε,(hLow.tilt none).trans hDε⟩,
      (hLow.weak none).trans hDε₂⟩
  have hdt : ‖η x none‖ ≤ D₀+2 := by
    have hs : 2*ε^5 ≤ 2 := mul_le_of_le_one_right (by norm_num) (pow_le_one₀ he.le he₁)
    exact (sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans (htime.trans hs))).trans
      (add_le_add hdt₀ le_rfl)
  have hbudget : 2*ε^5 + (H₀*ε^5)*(D₀+2) ≤ ε^2 := by
    calc
      _ = ((2 + H₀*(D₀+2))*ε^3)*ε^2 := by ring
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) hsmall
  have h₂ : 2*ε^5 ≤ ε^2 := (le_add_of_nonneg_right
    (by positivity : 0 ≤ (H₀*ε^5)*(D₀+2))).trans hbudget
  have h₁ : ε^5 ≤ ε^2 := pow_le_pow_of_le_one he.le he₁ (by decide)
  have hside (i : Axis) : ‖η x (sideIndex i) - η x₀ (sideIndex i)‖ ≤ ε^2 := by
    let a := t x * D (dy i) g x
    have h₀ : η x₀ (sideIndex i) = ξ x₀ (sideIndex i) := by
      have h := (hp₀ i).2.2
      rw [ht₀,zero_mul,zero_div,zero_smul,sub_zero] at h
      exact h
    have h₁' : η x (sideIndex i) = ξ x (sideIndex i) - a • η x none := by
      rw [ht₁,smul_smul,← div_eq_mul_inv]
      exact (hp i).2.2
    rw [h₀,h₁',sub_right_comm]
    have hbnd : ‖a • η x none‖ ≤ (H₀*ε^5)*(D₀+2) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hsl i) hdt (norm_nonneg _) (by positivity)
    exact (norm_sub_le _ _).trans ((add_le_add
      ((hξ (sideIndex i)).trans (by linarith only [pow_nonneg he.le 5] : ε^5 ≤ 2*ε^5))
      hbnd).trans hbudget)
  refine ⟨(hdrift [] (by simp)).trans h₁,?_⟩
  intro j
  cases j with
  | none => exact htime.trans h₂
  | some j =>
    fin_cases j
    · have hx : η x normalIndex = ξ x normalIndex := (hp 0).2.1
      have hx₀ : η x₀ normalIndex = ξ x₀ normalIndex := (hp₀ 0).2.1
      change ‖η x normalIndex - η x₀ normalIndex‖ ≤ _
      rw [hx,hx₀]
      exact (hξ normalIndex).trans h₁
    · exact hside 0
    · exact hside 1

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_word_recovery
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_state_tame
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_physical_change

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_projection
