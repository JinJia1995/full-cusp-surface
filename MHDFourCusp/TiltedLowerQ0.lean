import MHDFourCusp.TiltedLowerSourceMetric
import MHDFourCusp.TiltedTestedCurlBridge

/-! Separate the coefficient transport and the genuine curl inputs
of the lower Q₀ term on the same affine entrance column. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy
open PressureRows (Chart D Axis dy db HasD clockChange)
open Divergence (dt)
open scoped ContDiff

/-- A frozen packed argument differentiates only the coefficient map;
this is exactly the T term in the native product rule. -/
theorem lowerPackedZMap_D_native {G : Graph} {p : Point} (hG : G.FrameC1 p)
    (w : Q) (j : PressureEnergy.Dir) :
    D (vec j) (lowerPackedZMap G) p w =
      (G.c p).T (StripNorm.column w) (G.change p j) := by
  let W : Point → Col := fun _ => StripNorm.column w
  have hW : Graph.ColumnC1 W p :=
    ⟨contDiffAt_const, fun _ => contDiffAt_const, contDiffAt_const, fun _ => contDiffAt_const⟩
  have hS := hG.smooth hW
  have hP := (lowerPackedZMap_smooth hG).differentiableAt le_rfl
  have hd := ((HasD.eval hP (vec j)).apply (HasD.const p (vec j) w)).value
  have he : (fun y => (lowerPackedZMap G y) w) = G.Z W :=
    funext fun y => lowerPackedZMap_apply G y w
  rw [he, map_zero, add_zero] at hd
  rw [← hd]
  change fderiv ℝ (G.Z W) p (vec j) = _
  rw [← partial_eq hS.Z j, hS.Z_deriv, Column.Coeff.dZ_restore]
  have hz : (G.c p).Z (Graph.diff W p j) = 0 := by
    simp [Graph.diff, W, partialD, Cusp.LocalEnergy.sliceDeriv,
      Column.Coeff.Z, Column.Coeff.Y]
  rw [hz, zero_add]

/-- The matrix of the tilted time derivative is recovered before
taking its inverse. No reciprocal of the lapse is introduced. -/
theorem lower_q₀_affine_transport (G : Graph) (W : Point → Col) (w : Q)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hgt : D dt g x = 0) (hga : D db g x = 0)
    (hG : G.FrameC1 (affineClock t d₀ g x))
    (hw : W (affineClock t d₀ g x) = StripNorm.column w) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let c := G.c p
    let e := lowerCurlRows c (Graph.diff W p)
    let V := fun j => D (vec j) (lowerPackedZMap G ∘ F) x w
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    g x • L (c.Q₀ e (W p) (G.change p)) =
      V .t + g x • L ((∑ i, c.C i (c.ehat e i)) +
        f.σ p • V .a + ∑ i, f.D i p (V (.y i))) := by
  intro F p f a L c e V hs ha
  let T := fun j => c.T (W p) (G.change p j)
  let K := f.lowerClockMatrix p a
  have hLK (z : State) : L (K z) = z :=
    (f.lowerClockMatrix_ringInverse p a hG.state hs ha z).1
  let P := lowerPackedZMap G
  have hP : DifferentiableAt ℝ P p := (lowerPackedZMap_smooth hG).differentiableAt le_rfl
  have hT (j : PressureEnergy.Dir) : D (vec j) P p w = T j := by
    unfold T
    rw [hw]
    exact lowerPackedZMap_D_native hG w j
  have hchain {v z : Point} (h : HasD x v F z) :
      D v (P ∘ F) x = D z P p :=
    ((HasD.eval hP z).comp h).value
  have hFt : HasD x dt F (g x • dt) := by
    simpa only [F, affineClock, add_zero] using
      (PressureRows.clockChange_time t dt g x hg ht hgt).add (HasD.const x dt d₀)
  have hFa : HasD x db F db := by
    simpa only [F, affineClock, hga, mul_zero, zero_smul, add_zero] using
      (PressureRows.clockChange_side t dt g x db hg hb).add (HasD.const x db d₀)
  have hFi (i : Axis) : HasD x (dy i) F (dy i + a i • dt) := by
    simpa only [F, affineClock, a, lowerClockSlope, add_zero] using
      (PressureRows.clockChange_side t dt g x (dy i) hg (hy i)).add (HasD.const x (dy i) d₀)
  have hVt : V .t = g x • T .t := by
    change D dt (P ∘ F) x w = _
    rw [hchain hFt]
    change ((fderiv ℝ P p) (g x • (vec .t))) w = _
    rw [map_smul, ContinuousLinearMap.smul_apply]
    exact congrArg (g x • ·) (hT .t)
  have hVa : V .a = T .a := by
    change D db (P ∘ F) x w = _
    rw [hchain hFa]
    exact hT .a
  have hVi (i : Axis) : V (.y i) = T (.y i) + a i • T .t := by
    change D (dy i) (P ∘ F) x w = _
    rw [hchain (hFi i)]
    change ((fderiv ℝ P p) (vec (.y i) + a i • vec .t)) w = _
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    exact congrArg₂ (fun u v : State => u + a i • v) (hT (.y i)) (hT .t)
  have he : c.Q₀ e (W p) (G.change p) =
      K (T .t) + ((∑ i, c.C i (c.ehat e i)) +
        f.σ p • V .a + ∑ i, f.D i p (V (.y i))) := by
    change (∑ i, c.C i (c.ehat e i)) + T .t + f.σ p • T .a +
      (∑ i, f.D i p (T (.y i))) = _
    simp only [K, Fields.lowerClockMatrix_apply, hVa, hVi, map_add, map_smul, Finset.sum_add_distrib]
    abel
  rw [he, map_add, hLK, smul_add, hVt]

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureEnergy
open Recovery.Product (transverseCurlY transverseCurlK)

def lowerQ0Curl (c : PressureEnergy.Coeff) (X : PressureEnergy.Dir → Col) : State :=
  ∑ i, ∑ j, c.C i (c.C j (transverseCurlY c X i j))

def lowerCurlWSum (X : PressureEnergy.Dir → Col) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖(X (.y i)).w j - (X (.y j)).w i‖

def lowerCurlKSum (X : PressureEnergy.Dir → Col) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, |transverseCurlK X i j|

/-- The state curl here is the curl of the actual Y, not of W alone.
The extra geometry term contains the physical V, with its amplitude. -/
theorem lower_Q₀_rows_split (c : PressureEnergy.Coeff) (X : PressureEnergy.Dir → Col) :
    (∑ i, c.C i (c.ehat (lowerCurlRows c X) i)) =
      (∑ i, c.C i (c.ehat (lowerNativeRows c X) i)) + lowerQ0Curl c X := by
  have he (i : Fin 2) : c.ehat (lowerCurlRows c X) i =
      c.ehat (lowerNativeRows c X) i + ∑ j, c.C j (transverseCurlY c X i j) := by
    simp only [lowerCurlRows, Column.Coeff.ehat]
    abel
  simp only [he, lowerQ0Curl, map_add, map_sum, Finset.sum_add_distrib]

theorem lower_Q₀_curl_size (c : PressureEnergy.Coeff) (X : PressureEnergy.Dir → Col)
    {P ε : ℝ} (hP : 0 ≤ P) (hC : ∀ i, ‖c.C i‖ ≤ P)
    (hV : ‖c.V‖ ≤ P*ε^2) :
    ‖lowerQ0Curl c X‖ ≤ P^2 * (lowerCurlWSum X + (P*ε^2) * lowerCurlKSum X) := by
  have hc (i : Fin 2) (z : State) : ‖c.C i z‖ ≤ P*‖z‖ :=
    ((c.C i).le_opNorm z).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg _))
  have hY (i j : Fin 2) :
      transverseCurlY c X i j =
        ((X (.y i)).w j - (X (.y j)).w i) - transverseCurlK X i j • c.V := by
    unfold transverseCurlY transverseCurlK Column.Coeff.Y
    rw [sub_smul]
    abel
  have hrow (i j : Fin 2) :
      ‖c.C i (c.C j (transverseCurlY c X i j))‖ ≤
        P^2 * (‖(X (.y i)).w j - (X (.y j)).w i‖ + (P*ε^2)*|transverseCurlK X i j|) := by
    have hvec : ‖transverseCurlY c X i j‖ ≤
        ‖(X (.y i)).w j - (X (.y j)).w i‖ + (P*ε^2)*|transverseCurlK X i j| := by
      rw [hY]
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_smul, Real.norm_eq_abs, mul_comm (P*ε^2)]
      exact mul_le_mul_of_nonneg_left hV (abs_nonneg _)
    calc
      _ ≤ P * ‖c.C j (transverseCurlY c X i j)‖ := hc i _
      _ ≤ P * (P * ‖transverseCurlY c X i j‖) :=
        mul_le_mul_of_nonneg_left (hc j _) hP
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvec hP) hP).trans_eq
        (by ring)
  unfold lowerQ0Curl lowerCurlWSum lowerCurlKSum
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hrow i j)).trans_eq ?_)
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]

theorem lower_Q₀_curl_sqrtJ (c : PressureEnergy.Coeff) (X : PressureEnergy.Dir → Col)
    {P ε J : ℝ} (hP : 1 ≤ P) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (_hJ : 0 ≤ J) (hJ₁ : J ≤ 1) (hC : ∀ i, ‖c.C i‖ ≤ P)
    (hV : ‖c.V‖ ≤ P*ε^2) :
    Real.sqrt J * ‖lowerQ0Curl c X‖ ≤
      P^2 * (Real.sqrt J * lowerCurlWSum X) +
        (P^3 * ε * Real.sqrt J) * (ε * lowerCurlKSum X) ∧
    Real.sqrt J * ‖lowerQ0Curl c X‖ ≤
      P^3 * (Real.sqrt J * lowerCurlWSum X + ε * lowerCurlKSum X) := by
  have hP₀ : 0 ≤ P := by linarith
  have hw : 0 ≤ lowerCurlWSum X := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hk : 0 ≤ lowerCurlKSum X := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs := Real.sqrt_nonneg J
  have h₁ : Real.sqrt J * ‖lowerQ0Curl c X‖ ≤
      P^2 * (Real.sqrt J * lowerCurlWSum X) +
        (P^3 * ε * Real.sqrt J) * (ε * lowerCurlKSum X) :=
    (mul_le_mul_of_nonneg_left (lower_Q₀_curl_size c X hP₀ hC hV) hs).trans_eq (by ring)
  refine ⟨h₁, h₁.trans ?_⟩
  have ht : ε * Real.sqrt J ≤ 1 := by
    calc
      _ ≤ ε*1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hJ₁) he
      _ ≤ 1 := by simpa using he₁
  have hpow : P^2 ≤ P^3 :=
    (le_mul_of_one_le_right (sq_nonneg P) hP).trans_eq (by ring)
  have hgeo : P^3 * ε * Real.sqrt J ≤ P^3 := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right (pow_nonneg hP₀ _) ht
  exact (add_le_add (mul_le_mul_of_nonneg_right hpow (mul_nonneg hs hw))
    (mul_le_mul_of_nonneg_right hgeo (mul_nonneg he hk))).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open Recovery.Product (pulledScaledSize
  native_affine_word_curls_weighted entrance_column_curl_slots transverseCurlK)
open scoped ContDiff

/-- The already weighted physical curl estimate applies to the
actual Q₀ curl input, including the geometry part of the Y curl. -/
theorem lowerEntranceQ₀Curl_weighted (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hJ : ContDiffAt ℝ ∞ (q.J ∘ affineClock t d₀ g) x)
    (hK : ∀ i, ContDiffAt ℝ ∞ (q.K i ∘ affineClock t d₀ g) x)
    (hW : ∀ i, ContDiffAt ℝ ∞ (q.W i ∘ affineClock t d₀ g) x)
    (hdJ : DifferentiableAt ℝ (nativeAffineWord t d₀ g α q.J) (affineClock t d₀ g x))
    (hdK : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.K i)) (affineClock t d₀ g x))
    (hdW : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.W i)) (affineClock t d₀ g x))
    (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m ε Γ P : ℝ)
    (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hΓ : 0 ≤ Γ)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hSmall : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hi : Tendsto (fun z => clockChange t dt (fun u => (g u)⁻¹) (z-d₀))
      (𝓝 (affineClock t d₀ g x)) (𝓝 x))
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hclockG : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := ℝ × PressureRows.Slopes) (entranceClockSlope t g i)) x‖ ≤ Γ)
    (hclockW : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Fin 2 → State) (entranceClockSlope t g i)) x‖ ≤ Γ) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let X := Graph.diff W p
    m ^ (Recovery.Product.power α + 3/10) *
      (Real.sqrt (q.J p) * ‖lowerQ0Curl (G.c p) X‖) ≤
      18 * P^3 * ((2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)) := by
  intro F p G W X
  let HJ := nativeAffineWord t d₀ g α q.J
  let HK := fun i => nativeAffineWord t d₀ g α (q.K i)
  let HW := fun i => nativeAffineWord t d₀ g α (q.W i)
  let k := m ^ (Recovery.Product.power α + 3/10)
  let J := q.J p
  have hKslot (i j : Axis) : (X (.y i)).k j = D (dy i) (HK j) p :=
    (entrance_column_curl_slots q t d₀ g x α (.y i) hf hi hd).2.1 j
  have hWslot (i j : Axis) : (X (.y i)).w j = D (dy i) (HW j) p :=
    (entrance_column_curl_slots q t d₀ g x α (.y i) hf hi hd).2.2 j
  have hKK : lowerCurlKSum X =
      ∑ i : Axis, ∑ j : Axis, |D (dy i) (HK j) p - D (dy j) (HK i) p| := by
    simp only [lowerCurlKSum, transverseCurlK, hKslot]
  have hWW : lowerCurlWSum X =
      ∑ i : Axis, ∑ j : Axis, ‖D (dy i) (HW j) p - D (dy j) (HW i) p‖ := by
    simp only [lowerCurlWSum, hWslot]
  have hpool := native_affine_word_curls_weighted q t d₀ g x α ht hb hy hg hv hInv hl
    hJ hK hW hdJ hdK hdW N m ε Γ hm he hΓ hmJ hJ1 hα hf hclockG hclockW
  change k * (ε * (∑ i : Axis, |D db (HK i) p - D (dy i) HJ p|) +
      ε * (∑ i : Axis, ∑ j : Axis, |D (dy i) (HK j) p - D (dy j) (HK i) p|) +
      Real.sqrt J *
        (∑ i : Axis, ∑ j : Axis, ‖D (dy i) (HW j) p - D (dy j) (HW i) p‖)) ≤
      18 * ((2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)) at hpool
  rw [← hKK, ← hWW] at hpool
  have hk : 0 ≤ k := (Real.rpow_pos_of_pos hm _).le
  have hnormal : 0 ≤ ε * ∑ i : Axis, |D db (HK i) p - D (dy i) HJ p| :=
    mul_nonneg he (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hdrop : k * (Real.sqrt J * lowerCurlWSum X + ε * lowerCurlKSum X) ≤
      18 * ((2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)) := by
    refine le_trans ?_ hpool
    apply mul_le_mul_of_nonneg_left _ hk
    linarith only [hnormal]
  have hC : ∀ i, ‖(G.c p).C i‖ ≤ P := hSmall.C
  have hV : ‖(G.c p).V‖ ≤ P * ε^2 := hSmall.V
  have hb := (lower_Q₀_curl_sqrtJ (G.c p) X hSmall.one he he₁
    (hm.le.trans hmJ) hJ1 hC hV).2
  calc
    _ ≤ k * (P^3 * (Real.sqrt J * lowerCurlWSum X + ε * lowerCurlKSum X)) :=
      mul_le_mul_of_nonneg_left hb hk
    _ = P^3 * (k * (Real.sqrt J * lowerCurlWSum X + ε * lowerCurlKSum X)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hdrop
      (pow_nonneg (by linarith only [hSmall.one]) _)).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy
open PressureRows (Chart D Axis dy db HasD clockChange)
open Divergence (dt)

/-- Put the clock cancellation and the actual pressure-row split into
the same q₀ pairing used by the lower signed balance. -/
theorem entrance_lower_q₀_pair_split (q : Chart) (G : Graph)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hgt : D dt g x = 0) (hga : D db g x = 0)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hG : G.FrameC1 (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N := f.lowerClockMatrix p a - f.m p • f.M p
    let W := entranceWordColumn q t d₀ g α
    let w := jet α (state q ∘ F) x
    let V := fun j => D (vec j) (lowerPackedZMap G ∘ F) x w
    let c := G.c p
    let X := Graph.diff W p
    let q₀ := c.Q₀ (lowerCurlRows c X) (W p) (G.change p)
    let A := f.A p (N (G.Z W p))
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    g x * (2 * f.J p * A (L q₀)) =
      2 * f.J p * A (V .t) +
      g x * (2 * f.J p * A (L ((∑ i, c.C i (c.ehat (lowerNativeRows c X) i)) +
        f.σ p • V .a + ∑ i, f.D i p (V (.y i))))) +
      g x * (2 * f.J p * A (L (lowerQ0Curl c X))) := by
  intro F p f a L N W w V c X q₀ A hs ha
  have hW : W p = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hInv
  have h := lower_q₀_affine_transport G W w t d₀ g x ht hb hy hg hgt hga hG hW hs ha
  change g x • L q₀ = V .t + g x • L ((∑ i, c.C i (c.ehat (lowerCurlRows c X) i)) +
    f.σ p • V .a + ∑ i, f.D i p (V (.y i))) at h
  rw [lower_Q₀_rows_split] at h
  calc
    _ = 2 * f.J p * A (g x • L q₀) := by simp only [map_smul, smul_eq_mul]; ring
    _ = _ := by
      rw [h]
      simp only [map_smul, map_add, smul_eq_mul]
      ring

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureEnergy
open Cusp

theorem Fields.lower_sqrt_corrected_metric_from_norm (f : Fields) (p : Point) (a : Fin 2 → ℝ)
    (hu : f.U p ∈ Ω)
    (hs : ∀ i : Fin 2, axis (f.U p) i.succ ≤ 7/4)
    (ha : ∑ i, |a i| ≤ 1/4) (L : Mat) (hR : ∀ v, f.lowerClockMatrix p a (L v) = v)
    (hJ : 0 ≤ f.J p) (v : State) :
    Real.sqrt (f.J p * f.A p v (L v)) ≤
      (4/3 : ℝ) * Real.sqrt ‖f.A p‖ * (Real.sqrt (f.J p) * ‖v‖) := by
  have hA : f.A p v v ≤ ‖f.A p‖ * ‖v‖^2 := by
    calc
      _ ≤ ‖(f.A p v) v‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (f.A p v v)
      _ ≤ ‖f.A p v‖ * ‖v‖ := (f.A p v).le_opNorm v
      _ ≤ (‖f.A p‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((f.A p).le_opNorm v) (norm_nonneg _)
      _ = _ := by ring
  have hb := (f.lowerClockInverse_upper p a hu hs ha L hR v).trans
    (mul_le_mul_of_nonneg_left hA (show (0:ℝ) ≤ 16/9 by norm_num))
  apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb hJ)).trans_eq
  have hs₀ : Real.sqrt (16/9 : ℝ) = 4/3 := by
    rw [← Real.sqrt_sq (show (0:ℝ) ≤ 4/3 by norm_num)]
    congr 1
    norm_num
  rw [Real.sqrt_mul hJ, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16/9),
    Real.sqrt_mul (norm_nonneg (f.A p)), Real.sqrt_sq (norm_nonneg v), hs₀]
  ring

end MHDFourCusp.MHD.PressureEnergy

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open Recovery.Product (pulledScaledSize)
open scoped ContDiff

theorem lower_q₀_any_input_from_time_mass (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (q₀ : State) :
    let p := affineClock t d₀ g x
    let f := G.fields
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N := f.lowerClockMatrix p a - f.m p • f.M p
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (∀ i : Axis, |G.d i p| ≤ 7/4) →
    |f.m p| * bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    0 ≤ f.J p →
    |f.J p * f.A p (N (G.Z W p)) (L q₀)| ≤
      Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x) *
        Real.sqrt (f.J p * f.A p q₀ (L q₀)) := by
  intro p f a L N hu hs ha hd hm hJ
  have hbase := f.lower_q₀_spacing_product p a hu hs ha hm L
    (fun v => (f.lowerClockMatrix_ringInverse p a hu hs ha v).2) hJ (G.Z W p) q₀
  have hY : 0 ≤ G.squareY W p := by
    unfold Graph.squareY
    exact Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hu _
  have hi (i : Axis) : -(7/4 : ℝ) * |a i| ≤ a i * G.d i p := by
    have h' : |a i * G.d i p| ≤ (7/4 : ℝ) * |a i| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hd i) (abs_nonneg (a i))).trans_eq (mul_comm _ _)
    have h₀ := (abs_le.mp h').1
    linarith only [h₀]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum] at hsum
  have hYcoef : 0 ≤ 1 + ∑ i, a i * G.d i p := by linarith only [hsum,ha]
  have htime : f.A p (N (G.Z W p)) (G.Z W p) ≤ lowerTiltedMass G W p a := by
    rw [lower_time_form_on_existing_mass]
    exact le_add_of_nonneg_right (mul_nonneg hYcoef hY)
  have hc : affineLowerCurrent G W t d₀ g .t x = f.J p * lowerTiltedMass G W p a :=
    affineLowerCurrent_time G W t d₀ g x
  rw [hc]
  apply hbase.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htime hJ) (by norm_num)


/-- The true curl contribution is paid against the existing lower
time mass with one m⁻³ᐟ¹⁰ loss; the loss is not squared. -/
theorem lowerEntranceQ₀Curl_work_weighted (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hJ : ContDiffAt ℝ ∞ (q.J ∘ affineClock t d₀ g) x)
    (hK : ∀ i, ContDiffAt ℝ ∞ (q.K i ∘ affineClock t d₀ g) x)
    (hW : ∀ i, ContDiffAt ℝ ∞ (q.W i ∘ affineClock t d₀ g) x)
    (hdJ : DifferentiableAt ℝ (nativeAffineWord t d₀ g α q.J) (affineClock t d₀ g x))
    (hdK : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.K i)) (affineClock t d₀ g x))
    (hdW : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.W i)) (affineClock t d₀ g x))
    (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (m ε Γ P : ℝ)
    (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1) (hΓ : 0 ≤ Γ)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hSmall : SmallChange.Bounds q (affineClock t d₀ g x) ε P)
    (hi : Tendsto (fun z => clockChange t dt (fun u => (g u)⁻¹) (z-d₀))
      (𝓝 (affineClock t d₀ g x)) (𝓝 x))
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hclockG : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := ℝ × PressureRows.Slopes) (entranceClockSlope t g i)) x‖ ≤ Γ)
    (hclockW : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Fin 2 → State) (entranceClockSlope t g i)) x‖ ≤ Γ)
    (hs : ∀ i : Axis, PressureEnergy.axis (q.U (affineClock t d₀ g x)) i.succ ≤ 7/4)
    (ha : ∑ i : Axis, |lowerClockSlope t g x i| ≤ 1/4)
    (hdside : ∀ i : Axis, |(PressureEnergy.Solution.graph q cut ν).d i (affineClock t d₀ g x)| ≤ 7/4)
    (hmult : |(PressureEnergy.Solution.graph q cut ν).fields.m (affineClock t d₀ g x)| *
      bound (q.U (affineClock t d₀ g x))
        ((PressureEnergy.Solution.graph q cut ν).fields.K (affineClock t d₀ g x))
        ((PressureEnergy.Solution.graph q cut ν).fields.Λ (affineClock t d₀ g x)) ≤ 1/2) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let W := entranceWordColumn q t d₀ g α
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let N₀ := f.lowerClockMatrix p a - f.m p • f.M p
    let A := f.A p (N₀ (G.Z W p))
    let Qc := lowerQ0Curl (G.c p) (Graph.diff W p)
    let r := Real.sqrt ((17/9 : ℝ) * affineLowerCurrent G W t d₀ g .t x)
    let u := m ^ Recovery.Product.power α
    u^2 * |g x * (2 * f.J p * A (L Qc))| ≤
      48 * |g x| * Real.sqrt ‖f.A p‖ * P^3 * m ^ (-(3:ℝ)/10) *
        (u*r) * ((2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)) := by
  intro F p G f W a L N₀ A Qc r u
  let v := m ^ (Recovery.Product.power α + 3/10)
  let k := m ^ (-(3:ℝ)/10)
  let b := Real.sqrt (f.J p) * ‖Qc‖
  let z := Real.sqrt ‖f.A p‖
  let total := (2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)
  have hu : f.U p ∈ Ω := hv.self_of_nhds.ambient
  have hJ₀ : 0 ≤ f.J p := hm.le.trans hmJ
  have h0 := lower_q₀_any_input_from_time_mass G W t d₀ g x Qc hu hs ha hdside hmult hJ₀
  change |f.J p * A (L Qc)| ≤ r * Real.sqrt (f.J p * f.A p Qc (L Qc)) at h0
  have hm₀ := f.lower_sqrt_corrected_metric_from_norm p a hu hs ha L
    (fun w => (f.lowerClockMatrix_ringInverse p a hu hs ha w).2) hJ₀ Qc
  change Real.sqrt (f.J p * f.A p Qc (L Qc)) ≤ (4/3:ℝ) * z * b at hm₀
  have hwork : |g x * (2 * f.J p * A (L Qc))| ≤
      2 * |g x| * (r * ((4/3:ℝ)*z*b)) := by
    rw [show g x * (2 * f.J p * A (L Qc)) =
      (2*g x)*(f.J p * A (L Qc)) by ring, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left
      (h0.trans (mul_le_mul_of_nonneg_left hm₀ (Real.sqrt_nonneg _)))
      (mul_nonneg (by norm_num) (abs_nonneg _))
  have hcurl := lowerEntranceQ₀Curl_weighted q t d₀ g x α ht hb hy hg hv hInv hl
    hJ hK hW hdJ hdK hdW cut ν N m ε Γ P hm he he₁ hΓ hmJ hJ1 hα hf hSmall hi hd hclockG hclockW
  change v*b ≤ 18*P^3*total at hcurl
  have hk : 0 ≤ k := (Real.rpow_pos_of_pos hm _).le
  have hu₀ : 0 ≤ u := (Real.rpow_pos_of_pos hm _).le
  have hrr : 0 ≤ r := Real.sqrt_nonneg _
  have hzz : 0 ≤ z := Real.sqrt_nonneg _
  have huv : k*v = u := by
    unfold k v u
    rw [← Real.rpow_add hm]
    congr 1
    ring
  have hweight : u^2 = u*(k*v) := by rw [huv,pow_two]
  calc
    _ ≤ u^2 * (2 * |g x| * (r * ((4/3:ℝ)*z*b))) :=
      mul_le_mul_of_nonneg_left hwork (sq_nonneg u)
    _ = ((8/3:ℝ) * |g x| * z*k*(u*r))*(v*b) := by rw [hweight]; ring
    _ ≤ _ :=
      (mul_le_mul_of_nonneg_left hcurl (by positivity)).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy
open PressureRows (Chart clockChange)
open Divergence (dt)
open Recovery.Product (pulledScaledSize pulled_scaled_geometry_and_state)

private theorem lower_T_scaled_packed_bound (q : Chart) (p : Point) (j : PressureEnergy.Dir)
    {ε P : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1) (h : SmallChange.Bounds q p ε P) (w : Q) :
    ‖(c q p).T (StripNorm.column w) ((base q).change p j)‖ ≤
      (3*P+4*P^2)*ε*‖SmallDensity.scaled ε w‖ := by
  let c₀ := c q p
  let δ := (base q).change p j
  let u := StripNorm.column w
  let z := SmallDensity.scaled ε w
  let S := ‖z‖
  have hP : 0 ≤ P := by linarith only [h.one]
  have hS : 0 ≤ S := norm_nonneg _
  have hv : ‖u.v‖ ≤ S :=
    (norm_fst_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have hw (i : Fin 2) : ‖u.w i‖ ≤ S :=
    (norm_le_pi_norm z.2.2.2 i).trans
      ((norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z)))
  have hk (i : Fin 2) : ε * |u.k i| ≤ S := by
    have hk' := (norm_le_pi_norm z.2.1.2 i).trans
      ((norm_snd_le z.2.1).trans ((norm_fst_le z.2).trans (norm_snd_le z)))
    change ‖ε * u.k i‖ ≤ S at hk'
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg he] using hk'
  have hY (i : Fin 2) : ‖c₀.Y u i‖ ≤ S + P*ε*S := by
    unfold Column.Coeff.Y
    refine (norm_sub_le _ _).trans (add_le_add (hw i) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left h.V (abs_nonneg (u.k i))).trans_eq
      (show |u.k i| * (P*ε^2) = P*ε*(ε*|u.k i|) by ring)).trans
        (mul_le_mul_of_nonneg_left (hk i) (mul_nonneg hP he))
  have hrow (i : Fin 2) :
      ‖δ.C i (c₀.Y u i) - u.k i • c₀.C i δ.V‖ ≤ (P+2*P^2)*ε*S := by
    have h₁ : ‖δ.C i (c₀.Y u i)‖ ≤ (P*ε)*(S+P*ε*S) :=
      ((δ.C i).le_opNorm _).trans
        (mul_le_mul (h.dC j i) (hY i) (norm_nonneg _) (mul_nonneg hP he))
    have h₂ : ‖u.k i • c₀.C i δ.V‖ ≤ P^2*ε*S := by
      rw [norm_smul, Real.norm_eq_abs]
      have hV := ((c₀.C i).le_opNorm δ.V).trans
        (mul_le_mul (h.C i) (h.dV j) (norm_nonneg _) hP)
      calc
        _ ≤ |u.k i| * (P * (P*ε^2)) := mul_le_mul_of_nonneg_left hV (abs_nonneg _)
        _ = (P^2*ε)*(ε*|u.k i|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hk i) (mul_nonneg (sq_nonneg _) he)
    have hε : P^2*ε*ε*S ≤ P^2*ε*S := by
      have h := mul_le_mul_of_nonneg_right he₁ (mul_nonneg (mul_nonneg (sq_nonneg P) he) hS)
      nlinarith only [h]
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (by nlinarith only [hε]))
  have hM : ‖δ.M u.v‖ ≤ P*ε*S :=
    (δ.M.le_opNorm _).trans (mul_le_mul (h.dM j) hv (norm_nonneg _) (mul_nonneg hP he))
  change ‖c₀.T u δ‖ ≤ _
  unfold Column.Coeff.T
  refine (norm_add_le _ _).trans ((add_le_add hM ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => hrow i))).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    nsmul_eq_mul]
  ring

/-- For the native coefficient portion of q₀, the old packed word
alone is used. The retained amplitude makes the coefficient source
smaller by ε before whatever uniform bounds are used for P. -/
theorem entrance_lower_q₀_coefficient_input (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word) (N : ℕ)
    {m ε P : ℝ} (ht : t dt = 1)
    (hi : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hm : 0 < m) (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hα : 0 < α.length) (hN : α.length ≤ N)
    (hJ₀ : 0 ≤ q.J (affineClock t d₀ g x)) (hJ₁ : q.J (affineClock t d₀ g x) ≤ 1)
    (h : SmallChange.Bounds q (affineClock t d₀ g x) ε P) :
    let F := affineClock t d₀ g
    let p := F x
    let c₀ := c q p
    let G := base q
    let W := entranceWordColumn q t d₀ g α
    let T := fun j => c₀.T (W p) (G.change p j)
    m ^ Recovery.Product.power α *
      (Real.sqrt (q.J p) * ‖T .t + c₀.σ • T .a + ∑ i, c₀.D i (T (.y i))‖) ≤
      (1 + P*ε + 2*P) * ((3*P + 4*P^2)*ε) * pulledScaledSize q F ε N m x := by
  intro F p c₀ G W T
  let w := jet α (state q ∘ F) x
  let S := ‖SmallDensity.scaled ε w‖
  let B := (3*P+4*P^2)*ε
  have hP : 0 ≤ P := by linarith only [h.one]
  have hB : 0 ≤ B := by positivity
  have hS : 0 ≤ S := norm_nonneg _
  have hW : W p = StripNorm.column w := entranceWordColumn_at q t d₀ g α x ht hi
  have hT (j : PressureEnergy.Dir) : ‖T j‖ ≤ B*S := by
    change ‖c₀.T (W p) (G.change p j)‖ ≤ _
    rw [hW]
    exact lower_T_scaled_packed_bound q p j he he₁ h w
  have hσ : ‖c₀.σ • T .a‖ ≤ (P*ε)*(B*S) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h.sigma (hT _) (norm_nonneg _) (mul_nonneg hP he)
  have hD (i : Fin 2) : ‖c₀.D i (T (.y i))‖ ≤ P*(B*S) :=
    ((c₀.D i).le_opNorm _).trans (mul_le_mul (h.D i) (hT _) (norm_nonneg _) hP)
  have hsum : ‖T .t + c₀.σ • T .a + ∑ i, c₀.D i (T (.y i))‖ ≤
      (1+P*ε+2*P)*(B*S) := by
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (hT _) hσ))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hD i))).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, nsmul_eq_mul]
    ring
  have hE := (pulled_scaled_geometry_and_state q F ε x hm hJ₀ hJ₁ hα hN).2
  let a := m ^ Recovery.Product.power α
  have ha : 0 ≤ a := (Real.rpow_pos_of_pos hm _).le
  have hE' : a * (Real.sqrt (q.J p) * S) ≤ pulledScaledSize q F ε N m x := hE
  calc
    _ ≤ a * (Real.sqrt (q.J p) * ((1+P*ε+2*P)*(B*S))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)) ha
    _ = ((1+P*ε+2*P)*B) * (a*(Real.sqrt (q.J p)*S)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hE' (mul_nonneg (by positivity) hB)

end MHDFourCusp.MHD.PressureWord.Top
