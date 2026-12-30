import MHDFourCusp.TiltedLowerWordRecovery
import MHDFourCusp.TiltedLowerMaterialY
import MHDFourCusp.TiltedLowerAssembly

/-!
# The assembled lower balance in the transported transverse variables

The background is split into the Z terms and the three contributions
of the material columns. In particular the derivative of the spacing
in the time direction multiplies the new time mass. The ordinary,
curl and coefficient terms of the non-J row stay unchanged.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col vec partialD partial_eq correctedNormal totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

/-- Collect only the state column and multiplier terms. -/
def zBackground (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) : ℝ :=
  let F := affineClock t d₀ g
  let p := F x
  let f := G.fields
  let Z := G.Z W
  let V := f.M p (Z p)
  let C := lowerCorrectionForm G t d₀ g
  let J := f.J ∘ F
  let a := lowerClockSlope t g x
  let S := f.lowerSideMatrix p a
  let L := Ring.inverse (f.lowerClockMatrix p a)
  let c := G.c p
  let e := lowerCurlRows c (Graph.diff W p)
  let q₀ := c.Q₀ e (W p) (G.change p)
  let X := ∑ i : Axis, f.D i p (D (dy i) (Z ∘ F) x)
  let B := D db (Z ∘ F) x
  g x * (f.σ p * D db J x * f.mass p (Z p) (Z p) +
    ∑ i, D (dy i) J x * f.AD i p (Z p) (Z p)) +
  g x * (f.J p * lowerWork G W p a q₀ +
    2 * f.m p * f.J p * f.A p V (L (X + f.σ p • S B)) +
    f.regularForms p (Z p) (Z p)) -
  g x * f.m p * (2 * C x V (D db (f.M ∘ F) x (Z p)) + D db C x V V)

/-- The spacing part contains only spatial derivatives of the pulled J. -/
def advection (G : Graph) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) : ℝ :=
  let F := affineClock t d₀ g
  let p := F x
  let f := G.fields
  let J := f.J ∘ F
  g x * (f.σ p * D db J x - (∑ i, G.d i p * D (dy i) J x) +
    f.J p * (partialD .a f.σ p - ∑ i, partialD (.y i) (G.d i) p))

/-- Work in the new variables, including the derivative of the form. -/
def background (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) : ℝ :=
  let F := affineClock t d₀ g
  let p := F x
  let H := U G W t d₀ g
  let f := G.fields
  let L := direction (G.c p) (lowerClockSlope t g x) (g x)
  zBackground G W t d₀ g x +
    advection G t d₀ g x * square (f.A ∘ F) H x +
    f.J p * (∑ i, D L (f.A ∘ F) x (H i x) (H i x)) +
    2 * f.J p * ∑ i, f.A p (H i x) (D L (H i) x)

theorem old_background (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) :
    let p := affineClock t d₀ g x
    lowerBackground G W t d₀ g x =
      zBackground G W t d₀ g x + advection G t d₀ g x * G.squareY W p +
      g x * G.errorY W p + g x * TransportFlux.paired (G.c p) (W p) (G.fields.A p)
        (lowerActualYForce G W p) := by
  intro p
  simp only [lowerBackground, lowerOtherWork, lowerSpacingMass, lowerSpacingSide,
    Graph.lowerRegularCoefficient, zBackground, advection, Fin.sum_univ_two, p]
  ring

theorem advection_eq (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (cut : ℝ → ℝ) (ν : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0)
    (hgb : D db g x = 0) (h : Smooth q (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    advection G t d₀ g x = g x * G.compression p -
      D dt (q.J ∘ F) x * rate G t d₀ g x := by
  intro F p G
  let f := G.fields
  have hJ : DifferentiableAt ℝ q.J p := h.packed.snd.fst.fst.differentiableAt (by simp)
  have hpart (j : PressureEnergy.Dir) : partialD j f.J p = D (vec j) q.J p :=
    partial_eq hJ j
  have hd := affine_spacing_production_joint q t d₀ g x (f.σ p) 1
    (fun i => -G.d i p) ht hb hy hg h0 hgb h
  rw [G.compression_reassembled (PressureEnergy.Solution.spacing h.valid cut ν)]
  change g x * (f.σ p * D db (q.J ∘ F) x -
      (∑ i, G.d i p * D (dy i) (q.J ∘ F) x) +
      f.J p * (partialD .a f.σ p - ∑ i, partialD (.y i) (G.d i) p)) =
    g x * (f.driftJ p - (∑ i, G.d i p * partialD (.y i) f.J p) +
      f.J p * (partialD .a f.σ p - ∑ i, partialD (.y i) (G.d i) p)) -
      D dt (q.J ∘ F) x * (1 + ∑ i, (t x * D (dy i) g x) * G.d i p)
  simp only [PressureEnergy.Fields.driftJ, hpart, Fin.sum_univ_two, vec,
    dt, db, dy, Divergence.dx, F, p] at hd ⊢
  linear_combination -hd

/-- Restoring the lapse converts the native error from differentiating
the metric into the derivative in the pulled material direction. -/
theorem old_metric (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let c := G.c p
    let L := direction c (lowerClockSlope t g x) (g x)
    G.FrameC1 p →
    g x * G.errorY W p =
      c.J * ∑ i, D L (f.A ∘ F) x (G.Y W i p) (G.Y W i p) := by
  intro F p f c L hG
  have hA : DifferentiableAt ℝ f.A p := hG.A.differentiableAt le_rfl
  have hL := pull_direction c t d₀ g x ht hb hy hg h0 hgb
  let N := dt + c.σ • db - ∑ j, c.d j • dy j
  let B := c.D₀ (fun j => deriv (G.S p j) 0)
  have hN : D N f.A p = B := by
    simp only [D, N, map_add, map_smul, map_sub, map_sum]
    change c.D₀ (fun j => fderiv ℝ f.A p (vec j)) = _
    simp_rw [← partial_eq (E := LocalEnergy.Form State) (F := f.A) (x := p) hA]
    rfl
  have hd : D L (f.A ∘ F) x = g x • B := by
    refine ((HasD.eval hA (g x • N)).comp hL).value.trans ?_
    rw [← hN]
    simp only [D, map_smul] <;> rfl
  rw [hd]
  change g x * (c.J * ∑ i, B (G.Y W i p) (G.Y W i p)) = _
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Subtracting the mass term and the background gives identical
residuals. This is a pointwise identity for the commuted column,
independent of the source estimates. -/
theorem residual_eq (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (W : Point → Col) (cut : ℝ → ℝ) (ν : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (h : Smooth q (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let a := lowerClockSlope t g x
    let old := correctedNormal (affineLowerCurrent G W t d₀ g) (lowerFluxCorrection G W t d₀ g)
    G.FrameC1 p → Graph.ColumnC1 W p →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    totalDiv (current G W t d₀ g) x - D dt (q.J ∘ F) x * mass G W t d₀ g x -
      background G W t d₀ g x =
    totalDiv old x - D dt (q.J ∘ F) x * lowerTiltedMass G W p a -
      lowerBackground G W t d₀ g x := by
  intro F p G f a old hG hW hs ha
  have hd := current_div q cut ν t d₀ g x W ht hb hy hg h0 hgb h.valid hG hW hs ha
  have hadv := advection_eq q t d₀ g x cut ν ht hb hy (hg.differentiableAt (by decide))
    h0.self_of_nhds hgb h
  have herr := old_metric G W t d₀ g x ht hb hy (hg.differentiableAt (by decide))
    h0.self_of_nhds hgb hG
  have hforce : TransportFlux.material (G.c p) (G.curve W p) = lowerActualYForce G W p :=
    funext (lower_actual_Y_source (hG.smooth hW))
  have hJ : (G.c p).J = G.fields.J p := rfl
  dsimp only at hd hadv herr
  rw [hd, old_background, herr]
  unfold mass background
  dsimp only [old, a, f, p, F, G] at hforce hJ ⊢
  rw [hforce]
  simp only [hadv, hJ, defect, Finset.sum_sub_distrib]
  ring

private theorem move_background {d d₀ m m₀ b b₀ : ℝ}
    (h : d - m - b = d₀ - m₀ - b₀) (s : ℝ) :
    d + s - m = b - b₀ + (d₀ + s - m₀) := by
  linarith only [h]

/-- The fully commuted balance with the new time density. Its
transverse work is exactly the sum of the two pairings controlled by
`weighted_work`. -/
theorem commuted_balance
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (cut : ℝ → ℝ) (ν : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (h : Smooth q (affineClock t d₀ g x))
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
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let X := Graph.diff W p
    let P := entrancePressureOperator q t d₀ g
    let c := G.c p
    let f := G.fields
    let V := f.M p (G.Z W p)
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let work := lowerWork G W p a
    let out := lowerNonJFineMap c
    let r₀ := jet α (forcing q.e ∘ z) x - jet α P x (gradient z x)
    let rt := -(α.count none : ℝ) • step none P x (Pi.single none (jet α z x))
    let ro := clockOther α P z x
    let ri := interior 2 α P (gradient z) x
    G.FrameC1 p → Graph.ColumnC1 W p →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    totalDiv (current G W t d₀ g) x +
      g x * (f.m' p * f.A p V (L V)) - D dt (q.J ∘ F) x * mass G W t d₀ g x =
    background G W t d₀ g x +
      work (out (g x • r₀)) + work (out (g x • rt)) -
      work (out (g x • ro)) - work (out (g x • ri)) -
      work (g x • lowerNonJCurl c X) +
      work (g x • lowerNonJCoeffState c (W p) (G.change p .a)) +
      work (g x • lowerNonJCoeffGeom c (W p) (G.change p .a)) := by
  intro F p z G W X P c f V a L work out r₀ rt ro ri hG hW hs ha
  have hr := residual_eq q t d₀ g x W cut ν ht hb hy hg h0 hgb h hG hW hs ha
  have he := entrance_lower_commuted_balance q t d₀ g x α cut ν ht hb hy hg h0 hgb h
    hInv hL hZ hP hF hα hG hW hs ha
  rw [move_background hr, he]
  simp only [W, ← add_assoc, ← add_sub_assoc, sub_add_cancel] <;> rfl

/-- At order one the full derivative of the operator is already in r₀.
Keeping this case separate prevents counting its time slot twice. -/
theorem first_balance
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (cut : ℝ → ℝ) (ν : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0)
    (hgb : D db g x = 0) (h : Smooth q (affineClock t d₀ g x))
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧ g (clockChange t dt g y) = g y)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hZ : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hP : ContDiffAt ℝ ∞ (entrancePressureOperator q t d₀ g) x)
    (hF : (fun y => entrancePressureOperator q t d₀ g y
        (gradient (state q ∘ affineClock t d₀ g) y)) =ᶠ[𝓝 x]
      forcing q.e ∘ (state q ∘ affineClock t d₀ g))
    (hα : α.length = 1) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let G := PressureEnergy.Solution.graph q cut ν
    let W := entranceWordColumn q t d₀ g α
    let X := Graph.diff W p
    let P := entrancePressureOperator q t d₀ g
    let c := G.c p
    let f := G.fields
    let V := f.M p (G.Z W p)
    let a := lowerClockSlope t g x
    let L := Ring.inverse (f.lowerClockMatrix p a)
    let work := lowerWork G W p a
    let out := lowerNonJFineMap c
    let r₀ := jet α (forcing q.e ∘ z) x - jet α P x (gradient z x)
    G.FrameC1 p → Graph.ColumnC1 W p →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    totalDiv (current G W t d₀ g) x +
      g x * (f.m' p * f.A p V (L V)) - D dt (q.J ∘ F) x * mass G W t d₀ g x =
    background G W t d₀ g x +
      work (out (g x • r₀)) -
      work (g x • lowerNonJCurl c X) +
      work (g x • lowerNonJCoeffState c (W p) (G.change p .a)) +
      work (g x • lowerNonJCoeffGeom c (W p) (G.change p .a)) := by
  intro F p z G W X P c f V a L work out r₀ hG hW hs ha
  have hr := residual_eq q t d₀ g x W cut ν ht hb hy hg h0 hgb h hG hW hs ha
  have he := entrance_lower_first_balance q t d₀ g x α cut ν ht hb hy hg h0 hgb h
    hInv hL hZ hP hF hα hG hW hs ha
  rw [move_background hr, he]
  simp only [W, ← add_assoc, ← add_sub_assoc, sub_add_cancel] <;> rfl

/-- The old word bounds can be inserted into the corrected balance.
The same sum V occurs in the signed spacing term and, multiplied by
the physical spacing, in the corrected time current. -/
theorem entrance_mass_sum
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (cut : ℝ → ℝ) (ν : ℝ) (x : Point) (N : ℕ) (m : ℝ)
    {e : PressureRows.Eigen} {ε M L : ℝ} {K : Set Q}
    (he : 0 < ε) (heq : q.e = e.scaled ε)
    (hTest : StripNorm.UniformTest (symbols e) Top.form K M L)
    (hK : LowerMatrix.normalized ε (state q (affineClock t d₀ g x)) ∈ K)
    (hj : 0 ≤ q.J (affineClock t d₀ g x))
    (hJ : q.J (affineClock t d₀ g x) ≤ 1) :
    let p := affineClock t d₀ g x
    let G := PressureEnergy.Solution.graph q cut ν
    let f := G.fields
    let a := lowerClockSlope t g x
    let I := Hierarchy.lower N
    let W := entranceWordColumn q t d₀ g
    let V := ∑ α ∈ I, (m ^ power α)^2 * mass G (W α) t d₀ g x
    f.U p ∈ Ω →
    |f.m p| * PressureEnergy.bound (f.U p) (f.K p) (f.Λ p) ≤ 1/2 →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∀ i : Axis, |G.d i p| ≤ (7/4 : ℝ)) →
    (∑ i, |a i| ≤ (1/4 : ℝ)) →
    0 ≤ V ∧
    lowerWordMass q t d₀ g cut ν x N m ≤ (8 + 12*(L^2*M))*V ∧
    (∑ α ∈ I, (m ^ power α)^2 * current G (W α) t d₀ g .t x) = q.J p * V := by
  intro p G f a I W V hu hm hs hd ha
  have hP := entrance_lower_projection he heq hTest hK hj hJ
  have hM : 0 ≤ M := zero_le_one.trans hTest.major
  have hpos (α : Word) : 0 ≤ mass G (W α) t d₀ g x := by
    have hz : 0 ≤ f.A p (G.Z (W α) p) (G.Z (W α) p) :=
      ConeSpeed.metric_nonneg hu _
    have hh : 0 ≤ square (f.A ∘ affineClock t d₀ g) (U G (W α) t d₀ g) x :=
      Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hu _
    exact (add_nonneg (mul_nonneg (by norm_num) hz) (mul_nonneg (by norm_num) hh)).trans
      (mass_coercive G (W α) t d₀ g x hu hm hs hd ha)
  refine ⟨Finset.sum_nonneg (fun α _ => mul_nonneg (sq_nonneg _) (hpos α)), ?_, ?_⟩
  · unfold V
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro α _
    let T := lowerTiltedMass G (W α) p a
    have hT : 0 ≤ T := by
      have hY : 0 ≤ G.squareY (W α) p := by
        change 0 ≤ ∑ i, f.A p (G.Y (W α) i p) (G.Y (W α) i p)
        exact Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hu (G.Y (W α) i p)
      exact (mul_nonneg (by norm_num) (add_nonneg (ConeSpeed.metric_nonneg hu _) hY)).trans
        (lowerTiltedMass_coercive G (W α) p a hu hm hs hd ha)
    have hrec : T ≤ (8 + 12 * (Real.sqrt (L^2*M))^2) * mass G (W α) t d₀ g x :=
      lower_mass_le_material G (W α) t d₀ g x _ hu hm hs hd ha (hP _)
    rw [Real.sq_sqrt (by positivity : 0 ≤ L^2*M)] at hrec
    change (m ^ power α * Real.sqrt T)^2 ≤ _
    rw [mul_pow, Real.sq_sqrt hT, mul_left_comm (8 + 12*(L^2*M))]
    exact mul_le_mul_of_nonneg_left hrec (sq_nonneg _)
  · unfold V
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    have htime : current G (W α) t d₀ g .t x = q.J p * mass G (W α) t d₀ g x :=
      current_time G (W α) t d₀ g x
    rw [htime, mul_left_comm]

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.commuted_balance
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.first_balance

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.entrance_mass_sum
