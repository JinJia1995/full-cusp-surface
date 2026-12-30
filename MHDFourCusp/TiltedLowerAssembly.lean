import MHDFourCusp.TiltedLowerFirst
import MHDFourCusp.TiltedLowerNonJ

/-!
# The corrected current with the commuted pressure rows inserted

Work on one physical graph and at one point of its clock pullback.
The lapse is included in the row, and hence appears just once in each
term. The first identity is valid for an arbitrary smooth column. The
second inserts the commuted equations for an actual entrance word.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureEnergy
open PressureRows (Chart Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

def lowerWork (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ) :
    State →L[ℝ] ℝ :=
  let f := G.fields
  let K := f.lowerClockMatrix p a
  let N₀ := K - f.m p • f.M p
  (2:ℝ) • (f.A p (N₀ (G.Z W p))).comp (Ring.inverse K)

theorem lowerWork_apply (G : Graph) (W : Point → Col) (p : Point) (a : Axis → ℝ)
    (E : State) :
    let f := G.fields
    let K := f.lowerClockMatrix p a
    let N₀ := K - f.m p • f.M p
    lowerWork G W p a E = 2 * f.A p (N₀ (G.Z W p)) ((Ring.inverse K) E) := rfl

/-- Separate the ordinary row, spatial work and material terms so that
the normal image can be estimated without estimating its preimage
in the singular time norm. -/
def lowerOtherWork (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) : ℝ :=
  let F := affineClock t d₀ g
  let p := F x
  let f := G.fields
  let Z := G.Z W
  let V := f.M p (Z p)
  let a := lowerClockSlope t g x
  let S := f.lowerSideMatrix p a
  let L := Ring.inverse (f.lowerClockMatrix p a)
  let c := G.c p
  let e := lowerCurlRows c (Graph.diff W p)
  let q₀ := c.Q₀ e (W p) (G.change p)
  let Y := ∑ i : Axis, f.D i p (D (dy i) (Z ∘ F) x)
  let U := D db (Z ∘ F) x
  f.J p * lowerWork G W p a q₀ +
    2 * f.m p * f.J p * f.A p V (L (Y + f.σ p • S U)) +
    TransportFlux.paired c (W p) (f.A p) (lowerActualYForce G W p) +
    G.errorY W p + G.lowerRegularCoefficient W p

theorem lower_remaining_work (G : Graph) (W : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (hg0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (h : G.Smooth W (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    let f := G.fields
    let V := f.M p (G.Z W p)
    let a := lowerClockSlope t g x
    let c := G.c p
    let e := lowerCurlRows c (Graph.diff W p)
    let Q₁ := c.Q e (W p) (G.change p)
    f.U p ∈ Ω →
    (∀ i : Axis, PressureEnergy.axis (f.U p) i.succ ≤ 7/4) →
    (∑ i, |a i| ≤ 1/4) →
    (G.q p).M (G.q p).R = 0 →
    (∀ i, (G.q p).M ((G.q p).RK i) = (G.q p).C i (G.q p).R) →
    g x * (lowerRemaining G W p - 2 * f.m p * lowerCorrectionForm G t d₀ g x V
        (f.M p (D db (G.Z W ∘ F) x))) =
      lowerWork G W p a (g x • c.M Q₁) + g x * lowerOtherWork G W t d₀ g x := by
  intro F p f V a c e Q₁ hu hs ha hR hRi
  let L := Ring.inverse (f.lowerClockMatrix p a)
  have he := lower_actual_source_in_corrected_metric G W t d₀ g x
    ht hb hy hg hg0 hgb hn h hu hs ha hR hRi
  have hp := f.lower_nonJ_pair_adjoint p a hu L
    (fun w => (f.lowerClockMatrix_ringInverse p a hu hs ha w).2)
    (fun w => (f.lowerClockMatrix_ringInverse p a hu hs ha w).1)
    (G.Z W p) Q₁
  dsimp only at he hp
  rw [he, map_smul, smul_eq_mul]
  unfold lowerOtherWork
  simp only [lowerWork_apply]
  dsimp only [L, F, p, f, V, a, c, e, Q₁] at hp ⊢
  rw [hp]
  have rearrange (u J v w Y B C D₀ : ℝ) :
      u * (2 * v + 2 * J * w + Y + B + C + D₀) =
        u * (2 * v) + u * (J * (2 * w) + Y + B + C + D₀) := by ring
  exact rearrange _ _ _ _ _ _ _ _

/-- All terms in this expression are independent of the non-J row.
In particular the two derivatives of the correction form have not
been dropped. -/
def lowerBackground (G : Graph) (W : Point → Col) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) : ℝ :=
  let F := affineClock t d₀ g
  let p := F x
  let f := G.fields
  let V := f.M p (G.Z W p)
  let C := lowerCorrectionForm G t d₀ g
  let J := f.J ∘ F
  g x * (f.σ p * D db J x * lowerSpacingMass G W p +
    ∑ i, D (dy i) J x * lowerSpacingSide G W p i) +
  g x * lowerOtherWork G W t d₀ g x -
  g x * f.m p * (2 * C x V (D db (f.M ∘ F) x (G.Z W p)) + D db C x V V)

theorem entrance_lower_commuted_balance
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
    totalDiv (correctedNormal (affineLowerCurrent G W t d₀ g)
      (lowerFluxCorrection G W t d₀ g)) x +
      g x * (f.m' p * f.A p V (L V)) - D dt (q.J ∘ F) x * lowerTiltedMass G W p a =
    lowerBackground G W t d₀ g x +
      work (out (g x • r₀)) + work (out (g x • rt)) -
      work (out (g x • ro)) - work (out (g x • ri)) -
      work (g x • lowerNonJCurl c X) +
      work (g x • lowerNonJCoeffState c (W p) (G.change p .a)) +
      work (g x • lowerNonJCoeffGeom c (W p) (G.change p .a)) := by
  intro F p z G W X P c f V a L work out r₀ rt ro ri hG hW hs ha
  have hd := hg.differentiableAt (by decide)
  have hb₀ := entrance_lower_corrected_signed_balance q t d₀ g cut ν x α
    ht hb hy hg h0 hgb h hG hW hs ha
  have hr := lower_remaining_work G W t d₀ g x ht hb hy hd h0.self_of_nhds
    hgb hInv.self_of_nhds.1 (hG.smooth hW) hG.state hs ha h.valid.base.eigen
    (fun i => (h.valid.slope i).2)
  have he := entrance_nonJ_M_source_split q t d₀ g x α cut ν ht hb hy hd
    h0.self_of_nhds hgb hInv hL hZ hP hF hα
  dsimp only at hb₀ hr he
  have collect (s w o d : ℝ) : s + (w + o) - d = s + o - d + w := by abel
  rw [hb₀, hr, collect, he]
  simp only [map_add, map_sub, ← add_assoc, ← add_sub_assoc]
  rfl

/-- The first derivative of the actual entrance column. All the work of
differentiating the operator is in r₀, including its time slot. -/
theorem entrance_first_rows
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hP : ContDiffAt ℝ ∞ (entrancePressureOperator q t d₀ g) x)
    (hF : (fun z => entrancePressureOperator q t d₀ g z
        (gradient (state q ∘ affineClock t d₀ g) z)) =ᶠ[𝓝 x]
      forcing q.e ∘ (state q ∘ affineClock t d₀ g))
    (hα : α.length = 1) :
    let F := affineClock t d₀ g
    let p := F x
    let u := state q ∘ F
    let H := entranceWordColumn q t d₀ g α
    let P := entrancePressureOperator q t d₀ g
    let X := PressureEnergy.Graph.diff H p
    StripNorm.rowError (c q p) X =
      extract (jet α (forcing q.e ∘ u) x - jet α P x (gradient u x)) := by
  let F := affineClock t d₀ g
  let P := entrancePressureOperator q t d₀ g
  have ha := entrance_word_pressure_operator q t d₀ g x α ht hb hy hg h0 hgb hInv hL
  have hb' := clock_first_source (state q ∘ F) P (forcing q.e ∘ (state q ∘ F))
    x α hq hP hF hα
  dsimp only at ha ⊢
  change _ = extract _
  rw [← extract_assemble (e := StripNorm.rowError
    (c q (F x)) (PressureEnergy.Graph.diff (entranceWordColumn q t d₀ g α) (F x))), ha]
  simpa only [P, entrancePressureOperator, ContinuousLinearMap.comp_apply,physicalTiltedArrayCLM_apply] using
    congrArg extract hb'

theorem entrance_first_M_source_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (cut : ℝ → ℝ) (ν : ℝ)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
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
    let X := PressureEnergy.Graph.diff W p
    let P := entrancePressureOperator q t d₀ g
    let c := G.c p
    let e := lowerCurlRows c X
    let out := lowerNonJFineMap c
    let r₀ := jet α (forcing q.e ∘ z) x - jet α P x (gradient z x)
    g x • c.M (c.Q e (W p) (G.change p)) =
      out (g x • r₀) -
        g x • lowerNonJCurl c X +
        g x • lowerNonJCoeffState c (W p) (G.change p .a) +
        g x • lowerNonJCoeffGeom c (W p) (G.change p .a) := by
  intro F p z G W X P c e out r₀
  have hr : StripNorm.rowError c X = extract r₀ :=
    entrance_first_rows q t d₀ g x α ht hb hy hg h0 hgb hInv hL hZ hP hF hα
  have hM := lower_nonJ_M_row_split q G W p r₀ hr
  change c.M (c.Q e (W p) (G.change p)) =
    out r₀ - lowerNonJCurl c X + c.M (c.T (W p) (G.change p .a)) at hM
  rw [hM,lower_nonJ_coeff_split]
  simp only [map_add,map_sub,map_smul,smul_sub,smul_add]
  abel

theorem entrance_lower_first_balance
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
    totalDiv (correctedNormal (affineLowerCurrent G W t d₀ g)
      (lowerFluxCorrection G W t d₀ g)) x +
      g x * (f.m' p * f.A p V (L V)) - D dt (q.J ∘ F) x * lowerTiltedMass G W p a =
    lowerBackground G W t d₀ g x +
      work (out (g x • r₀)) -
      work (g x • lowerNonJCurl c X) +
      work (g x • lowerNonJCoeffState c (W p) (G.change p .a)) +
      work (g x • lowerNonJCoeffGeom c (W p) (G.change p .a)) := by
  intro F p z G W X P c f V a L work out r₀ hG hW hs ha
  have hd := hg.differentiableAt (by decide)
  have hb₀ := entrance_lower_corrected_signed_balance q t d₀ g cut ν x α
    ht hb hy hg h0 hgb h hG hW hs ha
  have hr := lower_remaining_work G W t d₀ g x ht hb hy hd h0.self_of_nhds
    hgb hInv.self_of_nhds.1 (hG.smooth hW) hG.state hs ha h.valid.base.eigen
    (fun i => (h.valid.slope i).2)
  have he := entrance_first_M_source_split q t d₀ g x α cut ν ht hb hy hd
    h0.self_of_nhds hgb hInv hL hZ hP hF hα
  dsimp only at hb₀ hr he
  have collect (s w o d : ℝ) : s + (w + o) - d = s + o - d + w := by abel
  rw [hb₀, hr, collect, he]
  simp only [map_add, map_sub, ← add_assoc, ← add_sub_assoc]
  rfl

end MHDFourCusp.MHD.PressureWord.Top
