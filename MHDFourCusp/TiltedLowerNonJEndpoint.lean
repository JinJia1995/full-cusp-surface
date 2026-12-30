import MHDFourCusp.TiltedLowerSquare
import MHDFourCusp.TiltedLowerWordRecovery
import MHDFourCusp.EntranceEndpointClockSource
import MHDFourCusp.EntranceEndpointNonlinear

/-!
# The lower endpoint before applying the normal matrix

Freeze the pressure test and replace its first output matrix by the
identity. The original first output is recovered by applying M once.
This leaves the linear source in the form needed by the lower square.
The shorter words and the derivatives of the clock use the same
spacing gain, so they can be combined before estimating their work.
-/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

private theorem first_output_before_M (c : SmallFrozen.Coeff) (ε : ℝ) (v : Rows) :
    let b := SmallFrozen.scaleCoeff ε c
    let b₀ := SmallFrozen.scaleCoeff ε { c with M := ContinuousLinearMap.id ℝ State }
    lowerNonJFineMap b v = b.M (fineTestMap b₀ v).1 := by
  intro b b₀
  change lowerNonJFineMap b v = b.M (lowerNonJFineMap b₀ v)
  rw [lowerNonJFineMap_apply, lowerNonJFineMap_apply]
  rfl

/-- The actual endpoint splits into a strong linear term with one
factor of amplitude and a weak term with a gain of three fifths.
Both estimates are made before M and include the physical lapse. -/
theorem entrance_lower_nonJ_endpoint_source
    (e : Eigen) (N : ℕ) (U D₀ : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U) (hD : 1 ≤ D₀)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ Cl Cn Cc : ℝ, 0 ≤ Cl ∧ 0 ≤ Cn ∧ 0 ≤ Cc ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (m ε M L Γ : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    SmallCoefficient.Low q p ε D₀ →
    0 < α.length → α.length ≤ N → 1 ≤ power α → t dt = 1 →
    t db = 0 → (∀ i : Axis, t (dy i) = 0) →
    D dt g x = 0 → D db g x = 0 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    PressureWord.Smooth q p →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    0 ≤ Γ →
    (∀ (κ : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) κ)) x‖ ≤ Γ) →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a x i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    let P := entrancePressureOperator q t d₀ g
    let r₀ := jet α (forcing q.e ∘ z) x - jet α P x (gradient z x)
    let cN := (symbols e).coeff (zN x)
    let R := fineTestMap { cN with M := ContinuousLinearMap.id ℝ State }
    let u := m ^ power α
    let T := lowerTiltedMass G W p (a x)
    let S := pulledScaledSize q F ε N m x
    ∃ E₁ E₂ : State,
      lowerNonJFineMap (c q p) (g x • r₀) = (c q p).M (E₁ + E₂) ∧
      u * ‖E₁‖ ≤ |g x| * ε * ‖R‖ * Cl * lowerWordCost M L * (u * Real.sqrt T + S) ∧
      m ^ (power α-3/5) * (Real.sqrt (q.J p) * ‖E₂‖) ≤
        |g x| * ‖R‖ * (ε*Cn + Γ*Cc) * S := by
  have hU₀ := zero_le_one.trans hU
  have hD₀ := zero_le_one.trans hD
  obtain ⟨Cl,hCl,hder⟩ := endpoint_fixed_native_derivative_bound e hKC hrK D₀ hD₀
  obtain ⟨Cn,hCn,hnon⟩ := endpoint_native_nonlinear_uniform e N U D₀ hKC hU₀ hD₀ hrK
  obtain ⟨Cc,hCc,hclock⟩ := entrance_endpoint_clock_homogeneous_source e N U hKC hU hrK
  refine ⟨Cl,Cn,Cc,hCl,hCn,hCc,?_⟩
  intro q t d₀ g cut ν x α m ε M L Γ F p z zN a G W f hm hmin hJ he he₁ heq
    hTest hK hGrad hα hN hp ht hb hy h0 hdb hv hi h hz hg ha hr hLow hΓ hClock
    hs htilt hd hmult P r₀ cN R u T S
  let J := q.J p
  let wN := jet α zN x
  let ξ := gradient (state q) p
  let ξN := SmallFrozen.normalizedGrad ε ξ
  let Ep := fun y => forcing q.e y - operator q.e y ξ
  let En := fun y => forcing e y - operator e y ξN
  let Y := fderiv ℝ En (zN x) wN
  let Z := nonlinear α En zN x
  let b := fun y => physicalTiltedArrayCLM (g y) (a y) (gradient z x)
  let O := operator q.e ∘ z
  let c₀ : SmallFrozen.Coeff := { cN with M := ContinuousLinearMap.id ℝ State }
  let R₀ := fineTestMap (SmallFrozen.scaleCoeff ε c₀)
  let Xl := g x • ((ε*ε) • R Y)
  let Xn := g x • ((ε*ε) • R Z)
  let Xc := g x • R₀ (interior 0 α O b x)
  let V := S / (ε * Real.sqrt J)
  let s := m ^ (power α-3/5)
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hs₀ : 0 ≤ s := Real.rpow_nonneg hm.le _
  have hJp : 0 < J := hm.trans_le hmin
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  have hV₀ : 0 ≤ V := div_nonneg hS₀ (mul_nonneg he.le (Real.sqrt_nonneg _))
  have hsz : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hReg : (symbols e).RegularAt (zN x) := hr.self_of_nhds
  have hscale (y : Point) : SmallFrozen.scaleQ ε (zN y) = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨wh,wk,wr⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c q p = SmallFrozen.scaleCoeff ε cN := by
    have hh := SmallFrozen.coeff_scale he.ne' hReg
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = _ at hh
    rw [hscale x,← heq] at hh
    exact hh
  have hE : ContDiffAt ℝ ∞ En (zN x) :=
    (forcing_smooth hReg).sub ((op_smooth hReg).clm_apply contDiffAt_const)
  have hNative : R₀ (jet α (Ep ∘ z) x) = (ε*ε) • R (Y + Z) := by
    have hEp : Ep ∘ z = (fun y => forcing (e.scaled ε) (SmallFrozen.scaleQ ε (zN y)) -
        operator (e.scaled ε) (SmallFrozen.scaleQ ε (zN y)) ξ) := by
      funext y
      change forcing q.e (z y) - operator q.e (z y) ξ = _
      rw [hscale y,heq]
    have hJet : jet α (En ∘ zN) x = Y + Z :=
      chain hsz hE (List.length_pos_iff_ne_nil.mp hα)
    rw [← hJet,hEp]
    change fineTestMap (SmallFrozen.scaleCoeff ε c₀) _ =
      (ε*ε) • fineTestMap c₀ (jet α (En ∘ zN) x)
    rw [fineTestMap_apply,fineTestMap_apply]
    exact endpoint_native_test_jet e zN x α c₀ ξ ξN ε he.ne' hr hsz
      (SmallFrozen.normalized_match he.ne' ξ)
  have hSplit : R₀ (g x • r₀) = Xl + (Xn - Xc) := by
    have hr₀ : r₀ = jet α (Ep ∘ z) x - interior 0 α O b x :=
      entrance_endpoint_native q t d₀ g x α ht hb hy hg h0 hdb hi.self_of_nhds.1 h hz ha
    rw [hr₀,map_smul,map_sub,hNative,map_add,smul_add,smul_sub,smul_add]
    exact add_sub_assoc _ _ _
  have hWord : u * (ε * ‖wN‖) ≤ lowerWordCost M L * (u * Real.sqrt T + S) :=
    (entrance_lower_word_recovery q t d₀ g cut ν x α N m hm he he₁ heq hTest hK hα hN ht
      hJ hv hi hz hs htilt hd hmult).2.2
  have hξN : ‖ξN‖ ≤ D₀ :=
    (pi_norm_le_iff_of_nonneg hD₀).mpr (SmallFrozen.normalized_grad_bound he hD₀ hGrad)
  have hY : ‖Y‖ ≤ Cl * ‖wN‖ := ((fderiv ℝ En (zN x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hder _ hK ξN hξN) (norm_nonneg _))
  have hZ : s * ‖Z‖ ≤ Cn * V :=
    hnon zN x ξN α m V hm (hmin.trans hJ) hV₀ hsz hK
      (normalized_state_tame q F x N m ε U hm hmin hJ he he₁ hU hz hLow) hξN hN hp
  have hNorm (v : Rows) :
      ‖g x • ((ε*ε) • R v)‖ ≤ |g x| * (ε*ε) * ‖R‖ * ‖v‖ := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he.le he.le)]
    calc
      _ ≤ |g x| * ((ε*ε)*(‖R‖*‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (R.le_opNorm v) (mul_nonneg he.le he.le)) (abs_nonneg _)
      _ = _ := by ring
  have hGeom (v : Rows) : R₀ (scaleRows ε 1 v) = ε • R v := by
    change fineTestMap (SmallFrozen.scaleCoeff ε c₀) _ = ε • fineTestMap c₀ v
    rw [fineTestMap_apply,fineTestMap_apply]
    exact row_frozen_fine_scale ε ε 1 (one_mul ε) c₀ v
  have hState (v : Rows) : R₀ (scaleRows 1 ε⁻¹ v) = R v := by
    change fineTestMap (SmallFrozen.scaleCoeff ε c₀) _ = fineTestMap c₀ v
    rw [fineTestMap_apply,fineTestMap_apply,
      row_frozen_fine_scale ε 1 ε⁻¹ (inv_mul_cancel₀ he.ne'),one_smul]
  have hXc : s * (Real.sqrt J * ‖Xc‖) ≤ |g x| * ‖R‖ * Γ * Cc * S :=
    hclock q t d₀ g x α m ε |g x| Γ R₀ R hm hmin hJ he he₁ heq hK (by omega)
      hN hp hi hz hg ha hr hLow hΓ hClock le_rfl hGeom hState
  have hXn : s * (Real.sqrt J * ‖Xn‖) ≤ |g x| * ‖R‖ * ε * Cn * S := by
    have hVS : Real.sqrt J * ((ε*ε)*V) = ε*S := by
      dsimp only [V]
      have hJne := (Real.sqrt_pos_of_pos hJp).ne'
      field_simp [he.ne',hJne] <;> ring
    calc
      _ ≤ s * (Real.sqrt J * (|g x| * (ε*ε) * ‖R‖ * ‖Z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hNorm Z) (Real.sqrt_nonneg _)) hs₀
      _ = (|g x| * ‖R‖*(Real.sqrt J*(ε*ε))) * (s*‖Z‖) := by ring
      _ ≤ (|g x| * ‖R‖*(Real.sqrt J*(ε*ε))) * (Cn*V) :=
        mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = (|g x| * ‖R‖*Cn) * (Real.sqrt J*((ε*ε)*V)) := by ring
      _ = _ := by rw [hVS]; ring
  refine ⟨Xl.1,(Xn-Xc).1,?_,?_,?_⟩
  · have hM : lowerNonJFineMap (c q p) (g x • r₀) = (c q p).M (R₀ (g x • r₀)).1 := by
      rw [hc]
      exact first_output_before_M cN ε _
    rw [hM,hSplit,Prod.fst_add]
  · have hXl := (norm_fst_le Xl).trans ((hNorm Y).trans
      (mul_le_mul_of_nonneg_left hY (by positivity)))
    calc
      _ ≤ u * (|g x| * (ε*ε) * ‖R‖ * (Cl * ‖wN‖)) := mul_le_mul_of_nonneg_left hXl hu
      _ = (|g x| * ε * ‖R‖ * Cl) * (u * (ε * ‖wN‖)) := by ring
      _ ≤ (|g x| * ε * ‖R‖ * Cl) * (lowerWordCost M L * (u * Real.sqrt T + S)) :=
        mul_le_mul_of_nonneg_left hWord (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ s * (Real.sqrt J * (‖Xn‖ + ‖Xc‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((norm_fst_le (Xn-Xc)).trans (norm_sub_le _ _))
          (Real.sqrt_nonneg _)) hs₀
      _ = s * (Real.sqrt J * ‖Xn‖) + s * (Real.sqrt J * ‖Xc‖) := by ring
      _ ≤ _ := (add_le_add hXn hXc).trans_eq (by ring)

/-- Pair a source decomposition made before applying M. The strong
part spends an arbitrarily small fraction of the normal square. The
weak part loses two fifths, independently of the choice of η. -/
theorem lower_nonJ_work_from_split (G : PressureEnergy.Graph) (W : Point → PressureEnergy.Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (E : State)
    (m r B₁ B₂ η : ℝ) (hm : 0 < m) (hη : 0 < η) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let K := f.lowerClockMatrix p a
    let L := Ring.inverse K
    let N₀ := K - f.m p • f.M p
    let Z := G.Z W p
    let V := f.M p Z
    let u := m ^ r
    let mass := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ≤ f.J p →
    (∃ E₁ E₂ : State, E = f.M p (E₁+E₂) ∧ u * ‖E₁‖ ≤ B₁ ∧
      m ^ (r-3/5) * (Real.sqrt (f.J p) * ‖E₂‖) ≤ B₂) →
    u^2 * |2 * f.A p (N₀ Z) (L E)| ≤
      η * (u^2 * f.A p V (L V)) + (6 * ‖f.A p‖ / η) * B₁^2 +
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * m ^ (-(2/5 : ℝ)) * (u * mass) * (‖f.M p‖ * B₂) := by
  intro p f a K L N₀ Z V u mass hu hs ha hd hmult hmJ hsrc
  obtain ⟨E₁,E₂,hE,hB₁,hB₂⟩ := hsrc
  have hu₀ : 0 ≤ u := Real.rpow_nonneg hm.le _
  have h₁ := f.lower_nonJ_absorb p a hu hs ha hmult Z E₁ hu₀ hη hB₁
  have hM : m ^ (r-3/5) * (Real.sqrt (f.J p) * ‖f.M p E₂‖) ≤ ‖f.M p‖ * B₂ := by
    calc
      _ ≤ m ^ (r-3/5) * (Real.sqrt (f.J p) * (‖f.M p‖ * ‖E₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((f.M p).le_opNorm _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg hm.le _)
      _ = ‖f.M p‖ * (m ^ (r-3/5) * (Real.sqrt (f.J p) * ‖E₂‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB₂ (norm_nonneg _)
  have h₂ := lower_nonJ_work_from_weak G W t d₀ g x (f.M p E₂) m r (3/5) (‖f.M p‖ * B₂)
    hm hu hs ha hd hmult hmJ hM
  have h₂' : u^2 * |2 * f.A p (N₀ Z) (L (f.M p E₂))| ≤
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * m ^ (-(2/5 : ℝ)) * (u * mass) * (‖f.M p‖ * B₂) := by
    rw [show -(2/5 : ℝ) = 3/5 - 1 by norm_num]
    exact h₂
  let A₀ := f.A p (N₀ Z)
  have hEq : 2 * A₀ (L E) = 2 * A₀ (L (f.M p E₁)) + 2 * A₀ (L (f.M p E₂)) := by
    rw [hE,map_add,map_add,map_add,mul_add]
  rw [hEq]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg u)).trans
    ((mul_add _ _ _).le.trans (add_le_add h₁ h₂'))

/-- Work of the endpoint of the actual commuted source on the tilted
cut, with no independently prescribed error or source bound. -/
theorem entrance_lower_nonJ_endpoint_work
    (e : Eigen) (N : ℕ) (U D₀ : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U) (hD : 1 ≤ D₀)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ Cl Cn Cc : ℝ, 0 ≤ Cl ∧ 0 ≤ Cn ∧ 0 ≤ Cc ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (m ε M L Γ : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    SmallCoefficient.Low q p ε D₀ →
    0 < α.length → α.length ≤ N → 1 ≤ power α → t dt = 1 →
    t db = 0 → (∀ i : Axis, t (dy i) = 0) →
    D dt g x = 0 → D db g x = 0 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    PressureWord.Smooth q p →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    0 ≤ Γ →
    (∀ (κ : ClockBranch) (β : Word), β.length ≤ N →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) κ)) x‖ ≤ Γ) →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a x i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    let P := entrancePressureOperator q t d₀ g
    let r₀ := jet α (forcing q.e ∘ z) x - jet α P x (gradient z x)
    let cN := (symbols e).coeff (zN x)
    let R := fineTestMap { cN with M := ContinuousLinearMap.id ℝ State }
    let u := m ^ power α
    let T := lowerTiltedMass G W p (a x)
    let S := pulledScaledSize q F ε N m x
    let K₀ := f.lowerClockMatrix p (a x)
    let L₀ := Ring.inverse K₀
    let N₀ := K₀ - f.m p • f.M p
    let Z := G.Z W p
    let V := f.M p Z
    let mass := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    let E := lowerNonJFineMap (c q p) (g x • r₀)
    let B₁ := |g x| * ε * ‖R‖ * Cl * lowerWordCost M L * (u * Real.sqrt T + S)
    let B₂ := |g x| * ‖R‖ * (ε*Cn + Γ*Cc) * S
    ∀ η : ℝ, 0 < η →
    u^2 * |2 * f.A p (N₀ Z) (L₀ E)| ≤
      η * (u^2 * f.A p V (L₀ V)) + (6 * ‖f.A p‖ / η) * B₁^2 +
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * m ^ (-(2/5 : ℝ)) * (u * mass) * (‖f.M p‖ * B₂) := by
  obtain ⟨Cl,Cn,Cc,hCl,hCn,hCc,hsrc⟩ :=
    entrance_lower_nonJ_endpoint_source e N U D₀ hKC hU hD hrK
  refine ⟨Cl,Cn,Cc,hCl,hCn,hCc,?_⟩
  intro q t d₀ g cut ν x α m ε M L Γ F p z zN a G W f hm hmin hJ he he₁ heq
    hTest hK hGrad hα hN hp ht hb hy h0 hdb hv hi h hz hg ha hr hLow hΓ hClock
    hs htilt hd hmult P r₀ cN R u T S K₀ L₀ N₀ Z V mass E B₁ B₂ η hη
  have hsplit := hsrc q t d₀ g cut ν x α m ε M L Γ hm hmin hJ he he₁ heq hTest hK
    hGrad hα hN hp ht hb hy h0 hdb hv hi h hz hg ha hr hLow hΓ hClock hs htilt hd hmult
  exact lower_nonJ_work_from_split G W t d₀ g x E m (power α) B₁ B₂ η hm hη
    h.valid.ambient hs htilt hd hmult hmin hsplit


/-! ## Positive words with no lower bound on the spacing exponent -/

private theorem lower_clock_strong_bound
    (E : Rows →L[ℝ] TestBlock) (O : Point → Grad Q →L[ℝ] Rows)
    (ξ : Grad Q) (l : ClockBranch → Point → ℝ) (x : Point) (α : Word)
    (N : ℕ) (m ε U C P Γ B : ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1)
    (he : 0 < ε) (hU : 1 ≤ U) (hC : 0 ≤ C) (hP : 0 ≤ P) (hΓ : 0 ≤ Γ) (hB : 0 ≤ B)
    (hα : α.length ≤ N)
    (hO : ContDiffAt ℝ ∞ O x)
    (hOT : Tame N m (B/ε) C O x)
    (hξ : ‖ξ‖ ≤ ε*U) (hξB : ‖ξ‖ ≤ U*B)
    (hMask : ∀ ν, ‖clockMaskCLM ν‖ ≤ P)
    (hClock : ∀ ν (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := TestBlock) (l ν)) x‖ ≤ Γ) :
    let R := fun ν y => E (O y (clockMaskCLM ν ξ))
    m ^ power α * ‖∑ ν : ClockBranch, lowerClock (l ν) α (R ν) x‖ ≤
      4 * (2:ℝ)^N * (Γ * (‖E‖ * C * P * U * B)) := by
  intro R
  let r := m ^ power α
  let K := Γ*(‖E‖*C*P*U*B)
  have hU₀ := zero_le_one.trans hU
  have hr : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hr₁ : r ≤ 1 := Real.rpow_le_one hm.le hm₁ (power_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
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

  have hb (ν : ClockBranch) (β : Word) (hβ : β.length ≤ N)
      (hp : power β ≤ power α) :
      r * ‖jet β (R ν) x‖ ≤ ‖E‖*C*P*U*B := by
    have aux : r * (‖jet β O x‖ * ‖ξ‖) ≤ C*U*B := by
      by_cases hnil : β = []
      · subst β
        calc
          _ = (r*‖jet [] O x‖)*‖ξ‖ := by ring
          _ ≤ C*(U*B) := mul_le_mul
            ((mul_le_of_le_one_left (norm_nonneg _) hr₁).trans hOT.value) hξB (norm_nonneg _) hC
          _ = _ := by ring
      · have hw := weaken hm hm₁ hp (norm_nonneg _)
          ((hOT β hβ).high (List.length_pos_of_ne_nil hnil))
        calc
          _ = (r*‖jet β O x‖)*‖ξ‖ := by ring
          _ ≤ (C*(B/ε))*(ε*U) := mul_le_mul hw hξ (norm_nonneg _) (by positivity)
          _ = _ := by field_simp [he.ne'] <;> ring
    calc
      _ ≤ r*(‖E‖*(‖jet β O x‖*(P*‖ξ‖))) := mul_le_mul_of_nonneg_left (hn ν β) hr
      _ = (‖E‖*P) * (r*(‖jet β O x‖*‖ξ‖)) := by ring
      _ ≤ (‖E‖*P)*(C*U*B) := mul_le_mul_of_nonneg_left aux (by positivity)
      _ = _ := by ring
  have hOne (ν : ClockBranch) : r * ‖lowerClock (l ν) α (R ν) x‖ ≤ (2:ℝ)^N*K := by
    rw [lowerClock,terms]
    refine sum_splits hα _ hm hK ?_
    intro β γ hsplit
    have hlen := Commutator.order_of_split hsplit
    have hdeg := split_degree hsplit
    have hp : power γ ≤ power α := power_mono (by linarith only [hdeg, degree_pos β])
    have hc := hClock ν β (by omega) (by omega)
    have hb₁ := hb ν γ (by omega) hp
    have hnorm := ((jet β (clockScalar (F := TestBlock) (l ν)) x).le_opNorm
      (jet γ (R ν) x)).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    calc
      _ ≤ r * (Γ*‖jet γ (R ν) x‖) := mul_le_mul_of_nonneg_left hnorm hr
      _ = Γ*(r*‖jet γ (R ν) x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb₁ hΓ
  calc
    _ ≤ r * (∑ ν : ClockBranch, ‖lowerClock (l ν) α (R ν) x‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hr
    _ ≤ ∑ _ν : ClockBranch, (2:ℝ)^N*K := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ν _ => hOne ν
    _ = _ := by simp [ClockBranch,K,mul_assoc]

private theorem lower_native_strong_bound
    (e : Eigen) (z : Point → Q) (x : Point) (ξ : Grad Q) (α : Word)
    (m ε B D₀ CF CO : ℝ) (hm : 0 < m) (he : 0 < ε) (hD : 0 ≤ D₀)
    (hz : ContDiffAt ℝ ∞ z x) (hr : (symbols e).RegularAt (z x)) (hξ : ‖ξ‖ ≤ D₀)
    (hF : m ^ power α * ‖jet α (forcing e ∘ z) x‖ ≤ CF*(B/ε))
    (hO : m ^ power α * ‖jet α (operator e ∘ z) x‖ ≤ CO*(B/ε)) :
    let E := fun y => forcing e y - operator e y ξ
    m ^ power α * ‖jet α (E ∘ z) x‖ ≤ (CF + D₀*CO)*(B/ε) := by
  intro E
  let F := forcing e ∘ z
  let O := operator e ∘ z
  let A := ContinuousLinearMap.apply ℝ Rows ξ
  let P := fun y => O y ξ
  have hFs : ContDiffAt ℝ ∞ F x := (forcing_smooth hr).comp x hz
  have hOs : ContDiffAt ℝ ∞ O x := (op_smooth hr).comp x hz
  have hPs : ContDiffAt ℝ ∞ P x := hOs.clm_apply contDiffAt_const
  have hjet : jet α (E ∘ z) x = jet α F x - jet α O x ξ := by
    have hn := jet_linear hPs (-(ContinuousLinearMap.id ℝ Rows)) α
    simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply] at hn
    have hA : jet α P x = jet α O x ξ := jet_linear hOs A α
    change jet α (fun y => F y - P y) x = _
    simp only [sub_eq_add_neg]
    rw [jet_add hFs hPs.neg,hn,hA]
  have hP : ‖jet α O x ξ‖ ≤ ‖jet α O x‖*D₀ :=
    ((jet α O x).le_opNorm ξ).trans (mul_le_mul_of_nonneg_left hξ (norm_nonneg _))
  rw [hjet]
  calc
    _ ≤ m ^ power α * (‖jet α F x‖ + ‖jet α O x‖*D₀) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl hP))
        (Real.rpow_nonneg hm.le _)
    _ = m ^ power α * ‖jet α F x‖ + D₀ * (m ^ power α * ‖jet α O x‖) := by ring
    _ ≤ CF*(B/ε) + D₀*(CO*(B/ε)) := add_le_add hF (mul_le_mul_of_nonneg_left hO hD)
    _ = _ := by ring


private theorem lower_gradient_unit_strong
    (z : Point → Q) (x : Point) (N : ℕ) (m ε U B : ℝ)
    (he : 0 < ε) (hN : 1 ≤ N) (hU : 0 ≤ U) (hB : 0 ≤ B)
    (hz : ContDiffAt ℝ ∞ z x)
    (hT : Tame N m (B/ε) U (LowerMatrix.normalized ε ∘ z) x) :
    ‖gradientUnits ε (gradient z x)‖ ≤ U*B := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hU hB)).mpr
  intro i
  have hp : power [i] = 0 := by
    have hd : degree [i] ≤ 6/5 := by simpa using degree_hi [i]
    rw [Recovery.Product.power_eq,max_eq_left (by linarith : degree [i]-96/5 ≤ 0)]
  have hh := (hT [i] (by simpa using hN)).high (by simp)
  have heq : LowerMatrix.normalized ε ∘ z = fun y => (ε⁻¹ • inputUnits ε) (z y) :=
    funext fun y => normalized_inputUnits ε he.ne' (z y)
  rw [hp,Real.rpow_zero,one_mul,heq,jet_linear hz (ε⁻¹ • inputUnits ε),
    ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),
    inv_mul_le_iff₀ he] at hh
  have hstep : gradientUnits ε (gradient z x) i = inputUnits ε (jet [i] z x) := by
    change inputUnits ε (step i z x) = inputUnits ε (jet [i] z x)
    rw [jet_cons] <;> rfl
  rw [hstep]
  exact hh.trans_eq (by field_simp [he.ne'] <;> ring)

/-- The all-order alternative uses the unweighted sum of lower
masses. Only positive clock derivatives enter Γ. To use this estimate
in a sum of work terms, count the cost once for each word to which
the alternative is applied. -/
theorem entrance_lower_nonJ_endpoint_all_orders
    (e : Eigen) (N : ℕ) (U D₀ : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U) (hD : 1 ≤ D₀)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ Cn Cc : ℝ, 0 ≤ Cn ∧ 0 ≤ Cc ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (m ε M L Γ : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    SmallCoefficient.Low q p ε D₀ →
    0 < α.length → α.length < N → t dt = 1 →
    t db = 0 → (∀ i : Axis, t (dy i) = 0) →
    D dt g x = 0 → D db g x = 0 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    PressureWord.Smooth q p →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    0 ≤ Γ →
    (∀ (κ : ClockBranch) (β : Word), 0 < β.length → β.length ≤ N-1 →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) κ)) x‖ ≤ Γ) →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a x i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    let P := entrancePressureOperator q t d₀ g
    let r₀ := jet α (forcing q.e ∘ z) x - jet α P x (gradient z x)
    let cN := (symbols e).coeff (zN x)
    let R := fineTestMap { cN with M := ContinuousLinearMap.id ℝ State }
    let u := m ^ power α
    let H₀ := lowerWordMass q t d₀ g cut ν x N m
    let S := pulledScaledSize q F ε N m x
    let K₀ := f.lowerClockMatrix p (a x)
    let L₀ := Ring.inverse K₀
    let N₀ := K₀ - f.m p • f.M p
    let Z := G.Z W p
    let V := f.M p Z
    let E := lowerNonJFineMap (c q p) (g x • r₀)
    let A₀ := |g x| * ‖R‖ * (ε*Cn + Γ*Cc) * lowerWordCost M L
    ∀ η : ℝ, 0 < η →
    u^2 * |2 * f.A p (N₀ Z) (L₀ E)| ≤
      η * (u^2 * f.A p V (L₀ V)) + (12 * ‖f.A p‖ / η * A₀^2) * (H₀ + S^2) := by
  have hU₀ := zero_le_one.trans hU
  have hD₀ := zero_le_one.trans hD
  obtain ⟨CF,hCF,hF⟩ := composition (N-1) (N-1) hKC hU₀
    (fun y hy => forcing_smooth (hrK y hy))
  obtain ⟨CO,hCO,hO⟩ := composition (N-1) (N-1) hKC hU₀
    (fun y hy => op_smooth (hrK y hy))
  let P₀ := ∑ κ : ClockBranch, ‖clockMaskCLM κ‖
  have hP₀ : 0 ≤ P₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let Cn := CF + D₀*CO
  let Cc := 4 * (2:ℝ)^(N-1) * (CO*P₀*U)
  refine ⟨Cn,Cc,by dsimp [Cn]; positivity,by dsimp [Cc]; positivity,?_⟩
  intro q t d₀ g cut ν x α m ε M L Γ F p z zN a G W f hm hmin hJ he he₁ heq
    hTest hK hGrad hα hN ht hb hy h0 hdb hv hi h hz hg ha hr hLow hΓ hClock
    hs htilt hd hmult P r₀ cN R u H₀ S K₀ L₀ N₀ Z V E A₀ η hη
  let B := lowerWordCost M L * (Real.sqrt H₀ + S)
  let ξ := gradient (state q) p
  let ξN := SmallFrozen.normalizedGrad ε ξ
  let ξg := gradientUnits ε (gradient z x)
  let Ep := fun y => forcing q.e y - operator q.e y ξ
  let En := fun y => forcing e y - operator e y ξN
  let b := fun y => physicalTiltedArrayCLM (g y) (a y) (gradient z x)
  let O := operator q.e ∘ z
  let c₀ : SmallFrozen.Coeff := { cN with M := ContinuousLinearMap.id ℝ State }
  let R₀ := fineTestMap (SmallFrozen.scaleCoeff ε c₀)
  let l := fun κ y => clockWeight (g y) (a y) κ
  let Y := fun κ y => R (operator e (zN y) (clockMaskCLM κ ξg))
  let Xc := ∑ κ : ClockBranch, lowerClock (l κ) α (Y κ) x
  let Xn := (ε*ε) • R (jet α (En ∘ zN) x)
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hH : 0 ≤ H₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) hS)
  have hV₀ := div_nonneg hB he.le
  have hN₁ : α.length ≤ N-1 := by omega
  have hsz : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hReg : (symbols e).RegularAt (zN x) := hr.self_of_nhds
  have hT : Tame (N-1) m (B/ε) U zN x :=
    entrance_lower_state_tame q t d₀ g cut ν x N m hm he he₁ heq hTest hK hU ht hJ hv hi hz
      hs htilt hd hmult hLow
  have hOT : Tame (N-1) m (B/ε) CO (operator e ∘ zN) x :=
    fun β hβ => hO hm (hmin.trans hJ) hV₀ hsz hK hT β hβ hβ
  have hξN : ‖ξN‖ ≤ D₀ :=
    (pi_norm_le_iff_of_nonneg hD₀).mpr (SmallFrozen.normalized_grad_bound he hD₀ hGrad)
  have hξg : ‖ξg‖ ≤ ε*U :=
    (gradient_units_endpoint_budget q F x N m ε U hm (hm.le.trans hmin) hJ he he₁ hU
      (by omega) hz hLow).1
  have hξB : ‖ξg‖ ≤ U*B :=
    lower_gradient_unit_strong z x (N-1) m ε U B he (by omega) hU₀ hB hz hT
  have hMask (κ : ClockBranch) : ‖clockMaskCLM κ‖ ≤ P₀ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ κ)
  have nonzeroSpace : Nontrivial (Grad Q →L[ℝ] Rows) := by
    let p₀ : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ PressureRows.Slopes).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × PressureRows.Slopes) H).comp
        (ContinuousLinearMap.snd ℝ State ((ℝ × PressureRows.Slopes) × H)))
    let p₁ : Grad Q →L[ℝ] ℝ := p₀.comp (ContinuousLinearMap.proj (none : Index))
    let p₂ : Grad Q →L[ℝ] Rows := p₁.prod 0
    let w₀ : Grad Q := fun _ => (0,(1,0),0)
    refine ⟨⟨p₂,0,?_⟩⟩
    intro h
    have h' := congrArg (fun p : Grad Q →L[ℝ] Rows => (p w₀).1) h
    change (1:ℝ) = 0 at h'
    exact one_ne_zero h'
  letI := nonzeroSpace

  have hCl (κ : ClockBranch) (β : Word) (hp : 0 < β.length) (hβ : β.length ≤ N-1) :
      ‖jet β (clockScalar (F := TestBlock) (l κ)) x‖ ≤ Γ :=
    (clockScalar_jet_norm_le (G := Grad Q →L[ℝ] Rows) (l κ) x β
      (clockWeight_smooth g a x hg hi.self_of_nhds.1 ha κ)).trans (hClock κ β hp hβ)
  have hXc : u * ‖Xc‖ ≤ ‖R‖*Γ*Cc*B := by
    have hOp : ContDiffAt ℝ ∞ (operator e ∘ zN) x := (op_smooth hReg).comp x hsz
    have hbound := lower_clock_strong_bound R (operator e ∘ zN) ξg l x α (N-1) m ε U CO P₀ Γ B
      hm (hmin.trans hJ) he hU hCO hP₀ hΓ hB hN₁ hOp hOT hξg hξB hMask hCl
    exact hbound.trans_eq (by dsimp only [Cc]; ring)
  have hXn : u * ‖Xn‖ ≤ ‖R‖*ε*Cn*B := by
    have hjet : u * ‖jet α (En ∘ zN) x‖ ≤ Cn*(B/ε) :=
      lower_native_strong_bound e zN x ξN α m ε B D₀ CF CO hm he hD₀ hsz hReg hξN
        ((hF hm (hmin.trans hJ) hV₀ hsz hK hT α hN₁ hN₁).high hα) ((hOT α hN₁).high hα)
    unfold Xn
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg he.le he.le)]
    calc
      _ ≤ u*((ε*ε)*(‖R‖*‖jet α (En ∘ zN) x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (R.le_opNorm _)
          (mul_nonneg he.le he.le)) hu
      _ = ((ε*ε)*‖R‖)*(u * ‖jet α (En ∘ zN) x‖) := by ring
      _ ≤ ((ε*ε)*‖R‖)*(Cn*(B/ε)) := mul_le_mul_of_nonneg_left hjet (by positivity)
      _ = _ := by field_simp [he.ne'] <;> ring
  have hscale (y : Point) : SmallFrozen.scaleQ ε (zN y) = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    rcases z y with ⟨wh,wk,wr⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he.ne']
  have hc : c q p = SmallFrozen.scaleCoeff ε cN := by
    have hh := SmallFrozen.coeff_scale he.ne' hReg
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε (zN x)) = _ at hh
    rw [hscale x,← heq] at hh
    exact hh
  have hGeom (v : Rows) : R₀ (scaleRows ε 1 v) = ε • R v := by
    change fineTestMap (SmallFrozen.scaleCoeff ε c₀) _ = ε • fineTestMap c₀ v
    rw [fineTestMap_apply,fineTestMap_apply]
    exact row_frozen_fine_scale ε ε 1 (one_mul ε) c₀ v
  have hState (v : Rows) : R₀ (scaleRows 1 ε⁻¹ v) = R v := by
    change fineTestMap (SmallFrozen.scaleCoeff ε c₀) _ = fineTestMap c₀ v
    rw [fineTestMap_apply,fineTestMap_apply,
      row_frozen_fine_scale ε 1 ε⁻¹ (inv_mul_cancel₀ he.ne'),one_smul]

  have hNative : R₀ (jet α (Ep ∘ z) x) = Xn := by
    have hEp : Ep ∘ z = (fun y => forcing (e.scaled ε) (SmallFrozen.scaleQ ε (zN y)) -
        operator (e.scaled ε) (SmallFrozen.scaleQ ε (zN y)) ξ) := by
      funext y
      change forcing q.e (z y) - operator q.e (z y) ξ = _
      rw [hscale y,heq]
    rw [hEp]
    change fineTestMap (SmallFrozen.scaleCoeff ε c₀) _ =
      (ε*ε) • fineTestMap c₀ (jet α (En ∘ zN) x)
    rw [fineTestMap_apply,fineTestMap_apply]
    exact endpoint_native_test_jet e zN x α c₀ ξ ξN ε he.ne' hr hsz
      (SmallFrozen.normalized_match he.ne' ξ)
  have hClockSplit : R₀ (interior 0 α O b x) = Xc :=
    entrance_endpoint_clock_exact_test q e t d₀ g x α ε R₀ R hGeom hState he.ne' heq hz
      hg hi.self_of_nhds.1 ha hr
  let X := g x • (Xn - Xc)
  have hE : E = f.M p X.1 := by
    have hM : lowerNonJFineMap (c q p) (g x • r₀) = (c q p).M (R₀ (g x • r₀)).1 := by
      rw [hc]
      exact first_output_before_M cN ε _
    have hr₀ : r₀ = jet α (Ep ∘ z) x - interior 0 α O b x :=
      entrance_endpoint_native q t d₀ g x α ht hb hy hg h0 hdb hi.self_of_nhds.1 h hz ha
    unfold E
    rw [hM,hr₀,map_smul,map_sub,hNative,hClockSplit] <;> rfl
  have hX : u * ‖X.1‖ ≤ A₀ * (Real.sqrt H₀ + S) := by
    have hh : ‖X‖ ≤ |g x| * (‖Xn‖ + ‖Xc‖) := by
      unfold X
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
    calc
      _ ≤ u * (|g x| * (‖Xn‖ + ‖Xc‖)) :=
        mul_le_mul_of_nonneg_left ((norm_fst_le X).trans hh) hu
      _ = |g x| * (u * ‖Xn‖ + u * ‖Xc‖) := by ring
      _ ≤ |g x| * (‖R‖*ε*Cn*B + ‖R‖*Γ*Cc*B) :=
        mul_le_mul_of_nonneg_left (add_le_add hXn hXc) (abs_nonneg _)
      _ = _ := by dsimp only [B,A₀]; ring
  have hsq : (Real.sqrt H₀ + S)^2 ≤ 2*(H₀+S^2) := by
    nlinarith only [sq_nonneg (Real.sqrt H₀-S),Real.sq_sqrt hH]
  have hyoung := f.lower_nonJ_absorb p (a x) h.valid.ambient hs htilt hmult Z X.1 hu hη hX
  have hcost : (6 * ‖f.A p‖ / η) * (A₀ * (Real.sqrt H₀ + S))^2 ≤
      (12 * ‖f.A p‖ / η * A₀^2) * (H₀ + S^2) := by
    rw [mul_pow,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
  rw [hE]
  exact hyoung.trans (add_le_add le_rfl hcost)


/-- The normal square in the corrected metric is bounded by the lower
mass without any smallness condition on the derivative of the cutoff. -/
theorem lower_normal_square_on_mass (G : PressureEnergy.Graph)
    (W : Point → PressureEnergy.Col) (p : Point) (a : Axis → ℝ) {L : ℝ}
    (hL : 0 ≤ L) :
    let f := G.fields
    let K := f.lowerClockMatrix p a
    let L₀ := Ring.inverse K
    let Z := G.Z W p
    let V := f.M p Z
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    ‖Z‖^2 ≤ L * f.A p Z Z →
    f.A p V (L₀ V) ≤
      (256/9 * ‖f.A p‖ * ‖f.M p‖^2 * L) * lowerTiltedMass G W p a := by
  intro f K L₀ Z V hu hs ha hd hmult hnorm
  let T := lowerTiltedMass G W p a
  have hT : f.A p Z Z ≤ 16 * T := by
    have hmass := lowerTiltedMass_coercive G W p a hu hmult hs hd ha
    have hY : 0 ≤ G.squareY W p := by
      unfold PressureEnergy.Graph.squareY
      exact Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg hu _
    change (1/16 : ℝ) * (f.A p Z Z + G.squareY W p) ≤ T at hmass
    linarith only [hmass,hY]
  have hV : f.A p V V ≤ ‖f.A p‖ * ‖V‖^2 := by
    have h := (f.A p).le_opNorm₂ V V
    rw [Real.norm_eq_abs,mul_assoc,← sq] at h
    exact (le_abs_self _).trans h
  have hM : ‖V‖^2 ≤ ‖f.M p‖^2 * (L*(16*T)) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) ((f.M p).le_opNorm Z) 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hnorm.trans
      (mul_le_mul_of_nonneg_left hT hL)) (sq_nonneg _))
  calc
    _ ≤ (16/9 : ℝ) * f.A p V V :=
      f.lowerClockInverse_upper p a hu hs ha L₀
        (fun z => (f.lowerClockMatrix_ringInverse p a hu hs ha z).2) V
    _ ≤ (16/9 : ℝ) * (‖f.A p‖ * (‖f.M p‖^2 * (L*(16*T)))) :=
      mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left hM (norm_nonneg (f.A p))))
        (by norm_num)
    _ = _ := by unfold T; ring

/-- The core uses one eighth of the normal square. Its threshold
includes the number of words because the all-order estimate uses the
same unweighted sum for each word. On the exterior we pay with the
actual tilted current, using only a lower bound on the local spacing. -/
theorem entrance_lower_nonJ_endpoint_sum
    (e : Eigen) (N : ℕ) (U D₀ : ℝ) {K : Set Q}
    (hKC : IsCompact K) (hU : 1 ≤ U) (hD : 1 ≤ D₀)
    (hrK : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ Cn Cc : ℝ, 0 ≤ Cn ∧ 0 ≤ Cc ∧
    ∀ (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (m ε M L Γ : ℝ),
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g
    let f := G.fields
    0 < m → m ≤ q.J p → q.J p ≤ 1 →
    0 < ε → ε ≤ 1 → q.e = e.scaled ε →
    StripNorm.UniformTest (symbols e) Top.form K M L → zN x ∈ K →
    SmallCoefficient.Low q p ε D₀ →
    t dt = 1 →
    t db = 0 → (∀ i : Axis, t (dy i) = 0) →
    D dt g x = 0 → D db g x = 0 →
    (∀ᶠ y in 𝓝 x, q.Valid (F y)) →
    (∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y) →
    PressureWord.Smooth q p →
    ContDiffAt ℝ ∞ z x → ContDiffAt ℝ ∞ g x →
    (∀ i, ContDiffAt ℝ ∞ (fun y => a y i) x) →
    (∀ᶠ y in 𝓝 x, (symbols e).RegularAt (zN y)) →
    (∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β zN x‖ ≤ U) →
    0 ≤ Γ →
    (∀ (κ : ClockBranch) (β : Word), 0 < β.length → β.length ≤ N-1 →
      ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
        (fun y => clockWeight (g y) (a y) κ)) x‖ ≤ Γ) →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a x i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    let P := entrancePressureOperator q t d₀ g
    let r₀ := fun α => jet α (forcing q.e ∘ z) x - jet α P x (gradient z x)
    let cN := (symbols e).coeff (zN x)
    let R := fineTestMap { cN with M := ContinuousLinearMap.id ℝ State }
    let H₀ := lowerWordMass q t d₀ g cut ν x N m
    let S := pulledScaledSize q F ε N m x
    let K₀ := f.lowerClockMatrix p (a x)
    let L₀ := Ring.inverse K₀
    let N₀ := K₀ - f.m p • f.M p
    let Z := fun α => G.Z (W α) p
    let V := fun α => f.M p (Z α)
    let E := fun α => lowerNonJFineMap (c q p) (g x • r₀ α)
    let I := Hierarchy.lower N
    let Y := ∑ α ∈ I, (m ^ power α)^2 * |2 * f.A p (N₀ (Z α)) (L₀ (E α))|
    let Q₀ := ∑ α ∈ I, (m ^ power α)^2 * f.A p (V α) (L₀ (V α))
    let D₁ := ∑ α ∈ I, (m ^ power α)^2 * affineLowerCurrent G (W α) t d₀ g .t x
    let C := ‖R‖ * (ε*Cn + Γ*Cc) * lowerWordCost M L
    let C₀ := 256/9 * ‖f.A p‖ * ‖f.M p‖^2 * L
    let C₁ := (I.card : ℝ) * 12 * ‖f.A p‖ * (g x*C)^2
    D₁ = q.J p * H₀ ∧
    (∀ κ : ℝ, 0 < g x → 0 < f.m' p →
      (I.card : ℝ) * 96 * ‖f.A p‖ * C^2 ≤ (κ*ε) * f.m' p →
      Y ≤ (g x*f.m' p/8) * Q₀ + g x*(κ*ε)*(H₀+S^2)) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ q.J p →
      Y ≤ ((C₀+C₁)/ρ)*(D₁+S^2)) := by
  obtain ⟨Cn,Cc,hCn,hCc,hbound⟩ :=
    entrance_lower_nonJ_endpoint_all_orders e N U D₀ hKC hU hD hrK
  refine ⟨Cn,Cc,hCn,hCc,?_⟩
  intro q t d₀ g cut ν x m ε M L Γ F p z zN a G W f hm hmin hJ he he₁ heq
    hTest hK hGrad ht hb hy h0 hdb hv hi h hz hg ha hr hLow hΓ hClock
    hs htilt hd hmult P r₀ cN R H₀ S K₀ L₀ N₀ Z V E I Y Q₀ D₁ C C₀ C₁
  let T := fun β => lowerTiltedMass G (W β) p (a x)
  have hL : 0 ≤ L := zero_le_one.trans hTest.metric
  have hH : 0 ≤ H₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT (β : Word) (hβ : β ∈ I) : 0 ≤ T β :=
    (entrance_lower_word_recovery q t d₀ g cut ν x β N m hm he he₁ heq hTest hK
      (List.length_pos_of_ne_nil (Finset.mem_erase.mp hβ).1) (Hierarchy.below hβ).le ht
      hJ hv hi hz hs htilt hd hmult).1
  have hmass : H₀ = ∑ β ∈ I, (m ^ power β)^2 * T β := by
    apply Finset.sum_congr rfl
    intro β hβ
    change (m ^ power β * Real.sqrt (T β))^2 = _
    rw [mul_pow,Real.sq_sqrt (hT β hβ)]
  have hD₁ : D₁ = q.J p * H₀ := by
    rw [hmass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    change (m ^ power β)^2 * affineLowerCurrent G (W β) t d₀ g .t x = _
    have heq' : affineLowerCurrent G (W β) t d₀ g .t x = q.J p * T β :=
      affineLowerCurrent_time G (W β) t d₀ g x
    rw [heq',mul_left_comm]
  have hQ : Q₀ ≤ C₀ * H₀ := by
    rw [hmass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro β _
    have hβ : f.A p (V β) (L₀ (V β)) ≤ C₀ * T β :=
      lower_normal_square_on_mass G (W β) p (a x) hL h.valid.ambient hs htilt hd hmult
        (hTest.form _ hK (Z β)).reverse
    exact (mul_le_mul_of_nonneg_left hβ (sq_nonneg _)).trans_eq (by ring)
  have hsum (η : ℝ) (hη : 0 < η) : Y ≤ η*Q₀ + (C₁/η)*(H₀+S^2) := by
    let D := 12 * ‖f.A p‖ / η *
      (|g x| * ‖R‖ * (ε*Cn + Γ*Cc) * lowerWordCost M L)^2 * (H₀+S^2)
    let B := fun β => (m ^ power β)^2 * f.A p (V β) (L₀ (V β))
    calc
      _ ≤ ∑ β ∈ I, (η * B β + D) := by
        apply Finset.sum_le_sum
        intro β hβ
        exact hbound q t d₀ g cut ν x β m ε M L Γ hm hmin hJ he he₁ heq hTest hK hGrad
          (List.length_pos_of_ne_nil (Finset.mem_erase.mp hβ).1) (Hierarchy.below hβ)
          ht hb hy h0 hdb hv hi h hz hg ha hr hLow hΓ hClock hs htilt hd hmult η hη
      _ = η*Q₀ + I.card * D := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      _ = _ := by
        dsimp only [D,C₁,C]
        simp only [mul_pow,sq_abs]
        ring
  refine ⟨hD₁,?_,?_⟩
  · intro κ hpos hrate hsmall
    have hcoeff : C₁ / (g x * f.m' p / 8) ≤ g x * (κ*ε) := by
      apply (div_le_iff₀ (by positivity : 0 < g x * f.m' p / 8)).mpr
      calc
        _ = ((g x)^2/8) * ((I.card : ℝ) * 96 * ‖f.A p‖ * C^2) := by dsimp only [C₁]; ring
        _ ≤ ((g x)^2/8) * (κ*ε*f.m' p) := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = _ := by ring
    exact (hsum _ (by positivity : 0 < g x * f.m' p / 8)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff (add_nonneg hH (sq_nonneg _))))
  · intro ρ hρ hρJ
    have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hext : ρ * (H₀+S^2) ≤ D₁+S^2 := by
      rw [hD₁,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hρJ hH)
        (mul_le_of_le_one_left (sq_nonneg _) (hρJ.trans hJ))
    have hq := hsum 1 one_pos
    rw [one_mul,div_one] at hq
    calc
      _ ≤ C₀ * (H₀ + S^2) + C₁ * (H₀ + S^2) :=
        hq.trans (add_le_add (hQ.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (sq_nonneg _)) hC₀)) le_rfl)
      _ = ((C₀+C₁)/ρ) * (ρ * (H₀+S^2)) := by field_simp [hρ.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hext (by positivity)

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_nonJ_endpoint_source
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_nonJ_endpoint_work
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_nonJ_endpoint_all_orders
#print axioms MHDFourCusp.MHD.PressureWord.Top.entrance_lower_nonJ_endpoint_sum
