import MHDFourCusp.TiltedLowerQ0EndpointClock

/-! Reassemble the actual ordinary lower q₀ rows with the physical
metric and test column. No new lapse or damping share is introduced. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- The noncentral clock commutator retains its integer multiplicities.
Each spatial input keeps the original exponent; the time replacement
is charged only by the common three-tenths bound in this sum. -/
theorem entrance_ordinary_clockOther_paid
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (m : ℝ) (BS BT : Index → ℝ)
    (hm : 0 < m) (hm₁ : m ≤ 1)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : g x ≠ 0)
    (ha : ∀ j : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy j) g y) x) :
    let p := affineClock t d₀ g x
    let z := state q ∘ affineClock t d₀ g
    let P := entrancePressureOperator q t d₀ g
    let O := operator q.e ∘ z
    let W := fun i : Index => jet (α.erase i) (gradient z) x
    let out := ordinaryQ0CLM (c q p)
    let S := fun i => g x • out (step i O x (spatialMask (W i)))
    let T := fun i => g x • out (step i P x (timeMask (W i)))
    let σ := Real.sqrt (q.J p)
    (∀ i ∈ α, m ^ power α * (σ * ‖S i‖) ≤ BS i) →
    (∀ i ∈ α, i ≠ none → m ^ power (none :: α.erase i) * (σ * ‖T i‖) ≤ BT i) →
    m ^ (power α+3/10) * (σ * ‖out (g x • clockOther α P z x)‖) ≤
      (α.count none : ℝ) * BS none +
        ∑ i ∈ Finset.univ.erase (none : Index), (α.count i : ℝ) * (BS i + BT i) := by
  intro p z P O W out S T σ hS hT
  let r := m ^ (power α+3/10)
  have hr : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hmul {n : ℕ} {v : State} : ‖n • v‖ = (n:ℝ)*‖v‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  have hsp (i : Index) (hi : i ∈ α) : r * (σ*‖S i‖) ≤ BS i :=
    weaken hm hm₁ (by linarith : power α ≤ power α+3/10)
      (mul_nonneg hσ (norm_nonneg _)) (hS i hi)
  have ht (i : Index) (hi : i ∈ α) (hi₀ : i ≠ none) : r * (σ*‖T i‖) ≤ BT i :=
    weaken hm hm₁ (shift_le hi none) (mul_nonneg hσ (norm_nonneg _)) (hT i hi hi₀)
  have h0 : r * (σ * ‖α.count none • S none‖) ≤ (α.count none : ℝ) * BS none := by
    by_cases hi : none ∈ α
    · rw [hmul]
      calc
        _ = (α.count none : ℝ) * (r*(σ*‖S none‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hsp none hi) (Nat.cast_nonneg _)
    · simp [List.count_eq_zero_of_not_mem hi]
  have h1 (i : Index) (hi₀ : i ≠ none) :
      r*(σ*‖α.count i • (S i+T i)‖) ≤ (α.count i : ℝ)*(BS i+BT i) := by
    by_cases hi : i ∈ α
    · rw [hmul]
      calc
        _ = (α.count i : ℝ) * (r*(σ*‖S i + T i‖)) := by ring
        _ ≤ (α.count i : ℝ) * (r*(σ*(‖S i‖+‖T i‖))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_add_le _ _) hσ) hr) (Nat.cast_nonneg _)
        _ = (α.count i : ℝ) * (r*(σ*‖S i‖)+r*(σ*‖T i‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hsp i hi) (ht i hi hi₀)) (Nat.cast_nonneg _)
    · simp [List.count_eq_zero_of_not_mem hi]
  have hsplit := entrance_ordinary_clockOther_split q t d₀ g x α h hq hg hn ha
  have hsplit' : out (g x • clockOther α P z x) = α.count none • S none +
      ∑ i ∈ Finset.univ.erase (none : Index), α.count i • (S i+T i) := by
    simpa only [out, P, O, W, z, p, S, T, smul_add] using hsplit
  rw [hsplit']
  change r * (σ * ‖_‖) ≤ _
  calc
    _ ≤ r * (σ*(‖α.count none • S none‖ +
        ∑ i ∈ Finset.univ.erase (none : Index), ‖α.count i • (S i+T i)‖)) := by
      apply mul_le_mul_of_nonneg_left _ hr
      apply mul_le_mul_of_nonneg_left _ hσ
      exact (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
    _ = r * (σ*‖α.count none • S none‖) +
        ∑ i ∈ Finset.univ.erase (none : Index), r * (σ*‖α.count i • (S i+T i)‖) := by
      simp only [mul_add,Finset.mul_sum]
    _ ≤ _ := add_le_add h0
      (Finset.sum_le_sum fun i hi => h1 i (Finset.mem_erase.mp hi).1)

/-- Reassemble the four independently estimated inputs on the exact same
ordinary q₀ row and pay it against the original lower time mass. The
worst factor is three tenths, from the single clock-word replacement. -/
theorem entrance_ordinary_q₀_work_of_components
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (m B₀ Bt Bo Bi : ℝ) (hm : 0 < m)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hZ : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hP : ContDiffAt ℝ ∞ (entrancePressureOperator q t d₀ g) x)
    (hF : (fun y => entrancePressureOperator q t d₀ g y
        (gradient (state q ∘ affineClock t d₀ g) y)) =ᶠ[𝓝 x]
      forcing q.e ∘ (state q ∘ affineClock t d₀ g))
    (hα : 2 ≤ α.length) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let G := base q
    let W := entranceWordColumn q t d₀ g α
    let X := PressureEnergy.Graph.diff W p
    let P := entrancePressureOperator q t d₀ g
    let c₀ := c q p
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let mass := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    let out := ordinaryQ0CLM c₀
    let E₀ := out (g x • (jet α (forcing q.e ∘ z) x - jet α P x (gradient z x)))
    let Et := out (g x • (α.count none • step none P x (Pi.single none (jet α z x))))
    let Eo := out (g x • clockOther α P z x)
    let Ei := out (g x • interior 2 α P (gradient z) x)
    let E := g x • (∑ i, c₀.C i (c₀.ehat (lowerNativeRows c₀ X) i))
    let σ := Real.sqrt (f.J p)
    q.Valid p →
    (∀ j : Axis, PressureEnergy.axis (f.U p) j.succ ≤ 7/4) →
    (∑ j, |a j| ≤ 1/4) →
    (∀ j : Axis, |G.d j p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    m ≤ f.J p → f.J p ≤ 1 →
    m ^ power α * (σ*‖E₀‖) ≤ B₀ →
    m ^ power α * (σ*‖Et‖) ≤ Bt →
    m ^ (power α+3/10) * (σ*‖Eo‖) ≤ Bo →
    m ^ (power α-3/5) * (σ*‖Ei‖) ≤ Bi →
    (m ^ (power α)) ^ 2 * |2 * f.J p * f.A p (N₀ (G.Z W p)) (L E)| ≤
      (8/3 : ℝ) * Real.sqrt ‖f.A p‖ * m ^ (-(3/10 : ℝ)) *
        (m ^ (power α) * mass) * (B₀+Bt+Bo+Bi) := by
  intro F p z G W X P c₀ f a L N₀ mass out E₀ Et Eo Ei E σ hv hs ha hd hmult hmin hJ hE₀ htE hoE hiE
  let r := m ^ (power α+3/10)
  have hr : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hsmall : m ≤ 1 := hmin.trans hJ
  have hEq : E = E₀ - Et - Eo - Ei :=
    entrance_lower_q₀_ordinary_split q t d₀ g x α ht hb hy hg h0 hgb hInv hL hZ hP hF hα
  have hsum₀ : r * (σ*‖E₀‖) ≤ B₀ :=
    weaken hm hsmall (by linarith : power α ≤ power α + 3/10)
      (mul_nonneg hσ (norm_nonneg _)) hE₀
  have hsumt : r * (σ*‖Et‖) ≤ Bt :=
    weaken hm hsmall (by linarith : power α ≤ power α + 3/10)
      (mul_nonneg hσ (norm_nonneg _)) htE
  have hsumi : r * (σ*‖Ei‖) ≤ Bi :=
    weaken hm hsmall (by linarith : power α - 3/5 ≤ power α + 3/10)
      (mul_nonneg hσ (norm_nonneg _)) hiE
  have hsum : r * (σ*‖E‖) ≤ B₀+Bt+Bo+Bi := by
    rw [hEq]
    calc
      _ ≤ r * (σ*(‖E₀‖+‖Et‖+‖Eo‖+‖Ei‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add_right
            ((norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)) _)) hσ) hr
      _ = r*(σ*‖E₀‖)+r*(σ*‖Et‖)+r*(σ*‖Eo‖)+r*(σ*‖Ei‖) := by ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add hsum₀ hsumt) hoE) hsumi
  have hw := entrance_lower_q₀_work_from_projected_norm q t d₀ g x α E m (-(3/10 : ℝ))
    (B₀+Bt+Bo+Bi) hm hv hs ha hd hmult hmin (by simpa only [sub_neg_eq_add] using hsum)
  exact hw

end MHDFourCusp.MHD.PressureWord.Top
