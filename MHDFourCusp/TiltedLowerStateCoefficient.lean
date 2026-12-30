import MHDFourCusp.TiltedLowerSquare
import MHDFourCusp.TiltedLowerWordRecovery

/-!
# Absorbing the state part of the old column

The normal derivative of M and both transverse matrices is small in
the physical unit. Test their action before applying the final M.
The normal square then absorbs the source with only an arbitrarily
small fraction of the unweighted compression mass.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
noncomputable section

namespace MHDFourCusp.MHD.PressureEnergy.Fields
open Cusp

private theorem square_cost {u T S g d ε η C A : ℝ} (hg : 0 < g) (hd : 0 < d)
    (hε : 0 ≤ ε) (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hsmall : 96*A*ε*C^2 ≤ η*d) :
    (6*A / (g*d/8)) * (g*ε*C*(u*Real.sqrt T+S))^2 ≤
      g*(η*ε)*(u^2*T + S^2) := by
  have hsq : (u*Real.sqrt T+S)^2 ≤ 2*(u^2*T + S^2) := by
    have he : (u*Real.sqrt T)^2 = u^2*T := by rw [mul_pow, Real.sq_sqrt hT]
    linarith only [sq_nonneg (u*Real.sqrt T-S),he]
  have hbound : 96*A*ε*C^2/d ≤ η := (div_le_iff₀ hd).mpr hsmall
  rw [mul_pow (g*ε*C)]
  calc
    _ ≤ (6*A / (g*d/8)) * ((g*ε*C)^2 * (2*(u^2*T + S^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (by positivity)
    _ = (96*A*ε*C^2/d) * (g*ε*(u^2*T + S^2)) := by field_simp; ring
    _ ≤ η * (g*ε*(u^2*T + S^2)) := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = _ := by ring

/-- A quantitative version for any column with its lapse included.
Here d is the physical derivative of the normal multiplier. -/
theorem lower_nonJ_eighth (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω) (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4)
    (hm : |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2)
    (z E : State) {u T S g d ε η C : ℝ}
    (hu₀ : 0 ≤ u) (hg : 0 < g) (hd : 0 < d) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hsmall : 96*‖f.A p‖*ε*C^2 ≤ η*d)
    (hb : u * ‖E‖ ≤ g*ε*C*(u*Real.sqrt T+S)) :
    let K := f.lowerClockMatrix p a
    let N₀ := K - f.m p • f.M p
    let L := Ring.inverse K
    let V := f.M p z
    u^2 * |2 * f.A p (N₀ z) (L (f.M p E))| ≤
      (g*d/8) * (u^2 * f.A p V (L V)) + g*(η*ε)*(u^2*T + S^2) := by
  intro K N₀ L V
  have hδ : 0 < g*d/8 := by positivity
  have hcost := square_cost (u := u) (S := S) (η := η) (C := C)
    hg hd hε hT (norm_nonneg (f.A p)) hsmall
  exact (f.lower_nonJ_absorb p a hu hs ha hm z E hu₀ hδ hb).trans
    (add_le_add_left hcost _)

end MHDFourCusp.MHD.PressureEnergy.Fields

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart Eigen Axis D dy clockChange)
open Recovery.Product
open Divergence (dt)
open scoped ContDiff

def stateCoefficientInput (w : PressureEnergy.Col) (δ : Column.Change (Fin 2) State) : State :=
  δ.M w.v + ∑ i, δ.C i (w.w i)

theorem stateCoefficientInput_norm (q : Chart) (p : Point) (w : Q)
    {P ε : ℝ} (hε : 0 ≤ ε) (h : SmallChange.Bounds q p ε P) :
    ‖stateCoefficientInput (StripNorm.column w) ((base q).change p .a)‖ ≤
      3*P*ε*‖w.2.2‖ := by
  let δ := (base q).change p .a
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have hm : ‖δ.M w.2.2.1‖ ≤ P*ε*‖w.2.2‖ :=
    (δ.M.le_opNorm _).trans (mul_le_mul (h.dM .a) (norm_fst_le w.2.2)
      (norm_nonneg _) (mul_nonneg hP hε))
  have hc (i : Axis) : ‖δ.C i (w.2.2.2 i)‖ ≤ P*ε*‖w.2.2‖ :=
    ((δ.C i).le_opNorm _).trans (mul_le_mul (h.dC .a i)
      ((norm_le_pi_norm w.2.2.2 i).trans (norm_snd_le w.2.2))
      (norm_nonneg _) (mul_nonneg hP hε))
  change ‖δ.M w.2.2.1 + ∑ i, δ.C i (w.2.2.2 i)‖ ≤ _
  rw [Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add hm
    ((norm_add_le _ _).trans (add_le_add (hc 0) (hc 1)))).trans_eq (by ring))

/-- The three coefficient derivatives act on the actual commuted word.
The share of the sign is independent of the minimum spacing. -/
theorem entrance_lower_state_coefficient
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (α : Word) (N : ℕ) (m : ℝ)
    {e : Eigen} {ε M H P η : ℝ} {K : Set Q}
    (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M H)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hα : 0 < α.length) (hN : α.length ≤ N) (ht : t dt = 1)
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
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let T := lowerTiltedMass G W p a
    let S := pulledScaledSize q F ε N m x
    let Z := G.Z W p
    let V := f.M p Z
    let u := m ^ power α
    let E := lowerNonJCoeffState (G.c p) (W p) (G.change p .a)
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    0 < f.m' p →
    96*‖f.A p‖*ε*(3*P*lowerWordCost M H)^2 ≤ η*f.m' p →
    u^2 * |2 * f.A p (N₀ Z) (L (g x • E))| ≤
      (g x*f.m' p/8) * (u^2 * f.A p V (L V)) + g x*(η*ε)*(u^2*T + S^2) := by
  intro F p G W f a L N₀ T S Z V u E hs ha hd hmult hpos hsmall
  let w := jet α (state q ∘ F) x
  let b := stateCoefficientInput (W p) (G.change p .a)
  have hcol : W p = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hi
  have hb : ‖b‖ ≤ 3*P*ε*‖w.2.2‖ := by
    unfold b
    rw [hcol]
    exact stateCoefficientInput_norm q p w he.le h
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  have hP : 0 ≤ P := zero_le_one.trans h.one
  have hr := entrance_lower_word_recovery q t d₀ g cut ν x α N m hm he he₁ heq hTest hK
    hα hN ht hJ hv hi hz hs ha hd hmult
  have heB : u * ‖g x • b‖ ≤ g x*ε*(3*P*lowerWordCost M H)*(u*Real.sqrt T+S) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hg]
    calc
      _ ≤ u * (g x * (3*P*ε*‖w.2.2‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hg.le) hu
      _ = (g x * (3*P*ε)) * (u*‖w.2.2‖) := by ring
      _ ≤ (g x * (3*P*ε)) * (lowerWordCost M H * (u*Real.sqrt T+S)) :=
        mul_le_mul_of_nonneg_left hr.2.1 (by positivity)
      _ = _ := by ring
  have heM : g x • E = f.M p (g x • b) := by rw [map_smul]; rfl
  rw [heM]
  exact f.lower_nonJ_eighth p a hv.self_of_nhds.ambient hs ha hmult Z (g x • b)
    hu hg hpos he.le hr.1 hsmall heB

end MHDFourCusp.MHD.PressureWord.Top
