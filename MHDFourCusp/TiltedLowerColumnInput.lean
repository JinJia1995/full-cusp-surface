import MHDFourCusp.TiltedLowerStateCoefficient

/-!
# The whole coefficient column before the normal matrix

The product rule gives a contribution from the old transverse slope
and a contribution from the state. We keep both inside the same M.
The geometry term uses only the strong component of the scaled jet.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen D Axis dy db clockChange)
open Recovery.Product
open Divergence (dt)
open scoped ContDiff

def coefficientGeometryInput (c : PressureEnergy.Coeff) (w : PressureEnergy.Col)
    (δ : Column.Change (Fin 2) State) : State :=
  -∑ i, w.k i • (δ.C i c.V + c.C i δ.V)

theorem coefficient_input_eq (c : PressureEnergy.Coeff) (w : PressureEnergy.Col)
    (δ : Column.Change (Fin 2) State) :
    c.T w δ = stateCoefficientInput w δ + coefficientGeometryInput c w δ := by
  unfold Column.Coeff.T Column.Coeff.Y stateCoefficientInput coefficientGeometryInput
  simp only [map_sub, map_smul, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

theorem coefficient_geometry_input_norm (q : Chart) (p : Point) (w : Q)
    {P ε : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (h : SmallChange.Bounds q p ε P) :
    let c := Top.c q p
    let δ := (base q).change p .a
    let wε := SmallDensity.scaled ε w
    ‖coefficientGeometryInput c (StripNorm.column w) δ‖ ≤
      (4*P^2*ε) * ‖wε - Frame.πH (Fin 2) State wε‖ := by
  intro c δ wε
  let u := StripNorm.column w
  let Y := ‖wε - Frame.πH (Fin 2) State wε‖
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have hgeo (i : Fin 2) : ε * |u.k i| ≤ Y := by
    change ε * |u.k i| ≤ ‖wε - Frame.πH (Fin 2) State wε‖
    let w' := wε - Frame.πH (Fin 2) State wε
    have h₁ : ‖w'.2.1.2 i‖ ≤ ‖w'‖ :=
      (norm_le_pi_norm w'.2.1.2 i).trans
        ((norm_snd_le w'.2.1).trans ((norm_fst_le w'.2).trans (norm_snd_le w')))
    have hk' : w'.2.1.2 i = ε * u.k i := by
      dsimp only [w']
      rw [Frame.complement]; rfl
    rw [hk'] at h₁
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg he] using h₁
  have hrow (i : Fin 2) : ‖δ.C i c.V + c.C i δ.V‖ ≤ (2*P^2) * ε^2 := by
    have h₁ := ((δ.C i).le_opNorm c.V).trans (mul_le_mul (h.dC .a i) h.V (norm_nonneg _) (mul_nonneg hP he))
    have h₂ := ((c.C i).le_opNorm δ.V).trans (mul_le_mul (h.C i) (h.dV .a)
      (norm_nonneg _) hP)
    calc
      _ ≤ (P*ε)*(P*ε^2) + P*(P*ε^2) := (norm_add_le _ _).trans (add_le_add h₁ h₂)
      _ = (P^2*ε^2)*(ε+1) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (by linarith only [he₁] : ε+1 ≤ 2) (by positivity)).trans_eq (by ring)
  have hmul (i : Fin 2) : ‖u.k i • (δ.C i c.V + c.C i δ.V)‖ ≤ (2*P^2*ε)*Y := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |u.k i| * ((2*P^2)*ε^2) := mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
      _ = (2*P^2*ε) * (ε*|u.k i|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgeo i) (by positivity)
  change ‖-∑ i, u.k i • (δ.C i c.V + c.C i δ.V)‖ ≤ (4*P^2*ε)*Y
  rw [norm_neg]
  have hsum : ‖∑ i : Fin 2, u.k i • (δ.C i c.V + c.C i δ.V)‖ ≤
      ∑ _ : Fin 2, (2*P^2*ε)*Y :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hmul i)
  simp only [Fin.sum_univ_two] at hsum ⊢
  exact hsum.trans_eq (by ring)

def coefficientCost (P M L : ℝ) := 3*P*lowerWordCost M L + 4*P^2

/-- This is the coefficient column of Q before the application of M.
The constant is chosen independently of the height of the multiplier. -/
theorem entrance_coefficient_input
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M L P : ℝ} {K : Set Q}
    (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hα : α ∈ Hierarchy.lower N) (ht : t dt = 1)
    (hJ : q.J (affineClock t d₀ g x) ≤ 1)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (affineClock t d₀ g y))
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hz : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : 0 < g x) (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let f := G.fields
    let a := lowerClockSlope t g x
    let T := lowerTiltedMass G W p a
    let S := pulledScaledSize q F ε N m x
    let u := m^power α
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) → (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    u * ‖g x • (G.c p).T (W p) (G.change p .a)‖ ≤
      g x * (ε * coefficientCost P M L) * (u*Real.sqrt T + S) := by
  intro F p G W f a T S u hs ha hd hmult
  let w := jet α (state q ∘ F) x
  let c₀ := G.c p
  let δ := G.change p .a
  let Δ := ‖SmallDensity.scaled ε w - Frame.πH (Fin 2) State (SmallDensity.scaled ε w)‖
  let B := u * Real.sqrt T + S
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have hlen : 0 < α.length := List.length_pos_of_ne_nil (Finset.mem_erase.mp hα).1
  have hN := (Hierarchy.below hα).le
  have hcol : W p = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hi
  have hV := (entrance_lower_word_recovery q t d₀ g cut ν x α N m hm he he₁ heq
    hTest hK hlen hN ht hJ hv hi hz hs ha hd hmult).2.1
  have hΔ : u * Δ ≤ S := (pulled_scaled_geometry_and_state q F ε x hm
    hv.self_of_nhds.positive.le hJ hlen hN).1
  have hsg : S ≤ B := le_add_of_nonneg_left (mul_nonneg hu (Real.sqrt_nonneg _))
  have hb : ‖c₀.T (W p) δ‖ ≤ 3*P*ε*‖w.2.2‖ + 4*P^2*ε*Δ := by
    rw [hcol, coefficient_input_eq]
    exact (norm_add_le _ _).trans (add_le_add (stateCoefficientInput_norm q p w he.le h)
      (coefficient_geometry_input_norm q p w he.le he₁ h))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hg, mul_left_comm]
  calc
    _ ≤ g x * (u * (3*P*ε*‖w.2.2‖ + 4*P^2*ε*Δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hu) hg.le
    _ = g x * (3*P*ε*(u*‖w.2.2‖) + 4*P^2*ε*(u*Δ)) := by ring
    _ ≤ g x * (3*P*ε*(lowerWordCost M L*B) + 4*P^2*ε*B) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hV (by positivity))
        (mul_le_mul_of_nonneg_left (hΔ.trans hsg) (by positivity))) hg.le
    _ = _ := by unfold B coefficientCost; ring

end MHDFourCusp.MHD.PressureWord.Top
