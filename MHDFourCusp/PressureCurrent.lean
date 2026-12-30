import MHDFourCusp.PressureCell
import MHDFourCusp.PressureEnergy

/-!
# Integrated MHD pressure energy on a finite strip

Each period cell has two transverse directions. We match the actual
graph data and the column at the two pairs of faces. The integrated
balance keeps the term νω'|MZ|², both compression rates and the signed
normal collar term. The source inequality uses the explicit pointwise
cost of the transverse Z derivative.

The result concerns the state columns at lower orders. Its right side
still contains the raw sources and the coefficient errors. No estimate
for higher commutators or for the geometric columns is implicit here.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy
open Cusp Set MeasureTheory
open scoped ContDiff

namespace Graph

variable (g : Graph) (v : Point → Col)

def advector : Dir → Point → ℝ
  | .t, x => g.fields.J x
  | .a, x => g.fields.J x * g.fields.σ x
  | .y i, x => -(g.fields.J x * g.d i x)

/-- The actual scalar flux at a point. Its restriction to a coordinate
line is the curve used in the product-rule calculation. -/
def current : Flux := fun j x =>
  g.fields.quadratic (g.Z v) j x + g.advector j x * g.squareY v x

theorem along (x : Point) (j : Dir) :
    (fun r => g.current v j (line x j r)) = g.flux v x j := by
  cases j <;> rfl

theorem current_eq (x : Point) (j : Dir) :
    g.current v j x = g.flux v x j 0 := by
  rw [← along]; simp only [line_zero]

def energy (b : Box) := b.mass (g.current v .t)

def central (x : Point) := g.fields.m' x * g.squareM v x

def drift (x : Point) :=
  g.fields.driftJ x * g.fields.A x (g.Z v x) (g.Z v x) +
    g.compression x * g.squareY v x

def signed (x : Point) := g.central v x - g.drift v x

def errors (e : Point → Errors) (x : Point) :=
  g.sourceZ v x (e x) + g.sourceY v x (e x) +
  partialD .a g.fields.B x (g.Z v x) (g.Z v x) +
  g.fields.remainder x (g.Z v x) (g.Z v x) + g.errorY v x

def cost (x : Point) :=
  2 * g.fields.J x * size (g.fields.U x) (g.Z v x) *
    ∑ i, size (g.fields.U x) (partialD (.y i) (g.Z v) x)

structure ColumnC1 (v : Point → Col) (x : Point) : Prop where
  j : ContDiffAt ℝ 1 (fun z => (v z).j) x
  k : ∀ i, ContDiffAt ℝ 1 (fun z => (v z).k i) x
  dv : ContDiffAt ℝ 1 (fun z => (v z).v) x
  w : ∀ i, ContDiffAt ℝ 1 (fun z => (v z).w i) x

structure FrameC1 (x : Point) : Prop where
  state : g.fields.U x ∈ Ω
  U : ContDiffAt ℝ 1 g.fields.U x
  K : ContDiffAt ℝ 1 g.fields.K x
  speed : ContDiffAt ℝ 1 g.fields.Λ x
  J : ContDiffAt ℝ 1 g.fields.J x
  drift : ContDiffAt ℝ 1 g.fields.σ x
  cutoff : ContDiffAt ℝ 1 g.cut (x (some 0))
  d : ∀ i, ContDiffAt ℝ 1 (g.d i) x
  V : ContDiffAt ℝ 1 g.V x
  ΛU : ContDiffAt ℝ 0 (fun z => (g.q z).ΛU) x
  R : ContDiffAt ℝ 1 (fun z => (g.q z).R) x

variable {g v} {x : Point} {b : Box}

namespace FrameC1

theorem smooth (h : g.FrameC1 x) (hv : ColumnC1 v x) : g.Smooth v x where
  regular := ⟨h.state, h.U.differentiableAt le_rfl, h.K.differentiableAt le_rfl,
    h.speed.differentiableAt le_rfl, h.J.differentiableAt le_rfl,
    h.drift.differentiableAt le_rfl, h.cutoff.differentiableAt le_rfl⟩
  d i := (h.d i).differentiableAt le_rfl
  V := h.V.differentiableAt le_rfl
  j := hv.j.differentiableAt le_rfl
  k i := (hv.k i).differentiableAt le_rfl
  dv := hv.dv.differentiableAt le_rfl
  w i := (hv.w i).differentiableAt le_rfl

theorem A (h : g.FrameC1 x) : ContDiffAt ℝ 1 g.fields.A x :=
  ((metric_smooth h.state).of_le (by simp)).comp x h.U

theorem M (h : g.FrameC1 x) : ContDiffAt ℝ 1 g.fields.M x :=
  (((pencil_smooth _ h.state (g.fields.K x)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp
    (g := Branch.pencil longitudinal transverse) (f := fun y => (g.fields.U y,g.fields.K y))
    x (h.U.prodMk h.K)).sub (h.speed.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ State)))

theorem D (h : g.FrameC1 x) (i : Fin 2) : ContDiffAt ℝ 1 (g.fields.D i) x :=
  ((symbol_smooth i.succ h.state).of_le (by simp)).comp x h.U

theorem C (h : g.FrameC1 x) (i : Fin 2) : ContDiffAt ℝ 1 (g.C i) x :=
  (h.D i).add ((h.d i).smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ State)))

theorem m (h : g.FrameC1 x) : ContDiffAt ℝ 1 g.fields.m x :=
  (contDiffAt_const (c := g.ν)).mul (h.cutoff.comp (f := Cartesian.longitudinal 2) x
    (Cartesian.longitudinal 2).contDiff.contDiffAt)

theorem B (h : g.FrameC1 x) : ContDiffAt ℝ 1 g.fields.B x := h.A.clm_comp h.M

theorem mass (h : g.FrameC1 x) : ContDiffAt ℝ 1 g.fields.mass x :=
  h.A.sub (h.m.smul (g := g.fields.B) h.B)

theorem form (h : g.FrameC1 x) (j : Dir) : ContDiffAt ℝ 1 (g.fields.flux j) x := by
  cases j with
  | t => exact h.J.smul (g := g.fields.mass) h.mass
  | a =>
    exact ((h.J.mul h.drift).smul (g := g.fields.mass) h.mass).add
      (h.B.sub (h.m.smul (g := g.fields.Q) (h.B.clm_comp h.M)))
  | y i => exact h.J.smul (g := g.fields.AD i) (h.A.clm_comp (h.D i))

theorem Y (h : g.FrameC1 x) (hv : ColumnC1 v x) (i : Fin 2) :
    ContDiffAt ℝ 1 (g.Y v i) x := (hv.w i).sub ((hv.k i).smul h.V)

theorem Z (h : g.FrameC1 x) (hv : ColumnC1 v x) : ContDiffAt ℝ 1 (g.Z v) x :=
  (h.M.clm_apply hv.dv).add (ContDiffAt.sum (s := Finset.univ)
    (f := fun i z => g.C i z (g.Y v i z)) (fun i _ => (h.C i).clm_apply (h.Y hv i)))

theorem squareY (h : g.FrameC1 x) (hv : ColumnC1 v x) : ContDiffAt ℝ 1 (g.squareY v) x :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => g.fields.A z (g.Y v i z) (g.Y v i z))
    (fun i _ => (h.A.clm_apply (h.Y hv i)).clm_apply (h.Y hv i))

theorem advector (h : g.FrameC1 x) (j : Dir) : ContDiffAt ℝ 1 (g.advector j) x := by
  cases j with
  | t => exact h.J
  | a => exact h.J.mul h.drift
  | y i => exact (h.J.mul (h.d i)).neg

theorem current (h : g.FrameC1 x) (hv : ColumnC1 v x) (j : Dir) :
    ContDiffAt ℝ 1 (g.current v j) x :=
  (((h.form j).clm_apply (h.Z hv)).clm_apply (h.Z hv)).add
    ((h.advector j).mul (h.squareY hv))

theorem divergence (h : g.FrameC1 x) (hv : ColumnC1 v x) :
    totalDiv (g.current v) x = ColumnFlux.divergence (g.flux v x) := by
  have hd (j : Dir) : diagonal (g.current v) j x = deriv (g.flux v x j) 0 := by
    rw [← along]
    exact (partial_eq ((h.current hv j).differentiableAt le_rfl) j).symm
  simp only [totalDiv, spaceDiv, hd, ColumnFlux.divergence, add_assoc]


theorem partial0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Point → E}
    (j : Dir) (h : ContDiffAt ℝ 1 F x) : ContDiffAt ℝ 0 (partialD j F) x := by
  have hd := (h.fderiv_right (m := 0) (by simp)).clm_apply (contDiffAt_const (c := vec j))
  exact hd.congr_of_eventuallyEq ((h.eventually (by simp)).mono
    fun _ hy => partial_eq (hy.differentiableAt le_rfl) j)

theorem central (h : g.FrameC1 x) (hv : ColumnC1 v x) :
    ContinuousAt (g.central v) x := by
  have hm : ContDiffAt ℝ 0 (deriv g.cut) (x (some 0)) :=
    (h.cutoff.fderiv_right (m := 0) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  have hd : ContDiffAt ℝ 0 g.fields.m' x :=
    (contDiffAt_const (c := g.ν)).mul (hm.comp (f := Cartesian.longitudinal 2) x
      (Cartesian.longitudinal 2).contDiff.contDiffAt)
  have hz := h.M.clm_apply (h.Z hv)
  exact hd.continuousAt.mul ((h.A.clm_apply hz).clm_apply hz).continuousAt

theorem compression (h : g.FrameC1 x) : ContDiffAt ℝ 0 g.compression x := by
  have hy : ContDiffAt ℝ 0 (fun z => ∑ i, partialD (.y i) (g.d i) z) x :=
    ContDiffAt.sum (f := fun i => partialD (.y i) (g.d i)) (s := Finset.univ)
      fun i _ => partial0 (.y i) (h.d i)
  exact (h.ΛU.clm_apply (h.R.of_le (by simp))).add
    ((h.J.of_le (by simp)).mul ((h.ΛU.clm_apply (h.V.of_le (by simp))).sub hy))

theorem drift_cont (h : g.FrameC1 x) (hv : ColumnC1 v x) :
    ContinuousAt (g.drift v) x := by
  have hd : ContDiffAt ℝ 0 g.fields.driftJ x :=
    (partial0 .t h.J).add ((h.drift.of_le (by simp)).mul (partial0 .a h.J))
  have hz := h.Z hv
  exact (hd.continuousAt.mul ((h.A.clm_apply hz).clm_apply hz).continuousAt).add
    (h.compression.continuousAt.mul (h.squareY hv).continuousAt)

theorem signed (h : g.FrameC1 x) (hv : ColumnC1 v x) :
    ContinuousAt (g.signed v) x := (h.central hv).sub (h.drift_cont hv)

theorem cost (h : g.FrameC1 x) (hv : ColumnC1 v x) :
    ContinuousAt (g.cost v) x := by
  have hz := h.Z hv
  have ha : ContDiffAt ℝ 0 g.fields.A x := h.A.of_le (by simp)
  have hy (i : Fin 2) : ContinuousAt
      (fun z => size (g.fields.U z) (partialD (.y i) (g.Z v) z)) x := by
    have hd := partial0 (.y i) hz
    exact ((ha.clm_apply hd).clm_apply hd).continuousAt.sqrt
  unfold Graph.cost
  simp only [Fin.sum_univ_two]
  exact ((continuousAt_const.mul h.J.continuousAt).mul
    ((h.A.clm_apply hz).clm_apply hz).continuousAt.sqrt).mul ((hy 0).add (hy 1))

theorem balance (h : g.FrameC1 x) (hv : ColumnC1 v x) {e : Point → Errors}
    (he : g.balance v x (e x)) :
    totalDiv (g.current v) x + g.signed v x =
      g.errors v e x + g.fields.cross (g.Z v) x := by
  rw [h.divergence hv, Graph.signed, Graph.drift, Graph.central, Graph.errors]
  rw [Graph.balance] at he
  linarith only [he]

end FrameC1

/-- In the transverse flux the cutoff multiplier is absent. Matching
only the original graph frame and the actual column suffices. -/
theorem current_y (g : Graph) (v : Point → Col) (i : Fin 2) (x : Point) :
    g.current v (.y i) x =
    (g.q x).J * metric (g.q x).U ((g.q x).D i (g.Z v x)) (g.Z v x) +
      (-((g.q x).J * (g.q x).d i)) *
        TransportFlux.square (coeff (g.q x)) (v x) (metric (g.q x).U) := rfl

theorem periodic (i : Fin 2) {p : Point} (hq : Function.Periodic g.q p)
    (hv : Function.Periodic v p) : Function.Periodic (g.current v (.y i)) p := by
  intro z
  simp only [current_y, Z, c, hq z, hv z]

structure StripData (b : Box) (g : Graph) (v : Point → Col) : Prop where
  frame : b.On g.FrameC1
  col : b.On (ColumnC1 v)
  paired : ∀ i, Function.Periodic g.q (b.shift i)
  matched : ∀ i, Function.Periodic v (b.shift i)

namespace StripData

theorem regular (h : StripData b g v) : b.RegularFlux (g.current v) where
  smooth := fun t ht z hz => (h.frame t ht z hz).current (h.col t ht z hz)
  periodic := fun i => periodic i (h.paired i) (h.matched i)

theorem signed (h : StripData b g v) : b.Joint (g.signed v) :=
  Box.Joint.of_at fun t ht z hz => (h.frame t ht z hz).signed (h.col t ht z hz)

theorem cost (h : StripData b g v) : b.Joint (g.cost v) :=
  Box.Joint.of_at fun t ht z hz => (h.frame t ht z hz).cost (h.col t ht z hz)

variable {e : Point → Errors}

theorem identity (h : StripData b g v) (he : b.On fun z => g.balance v z (e z)) :
    g.energy v b b.stop + b.volume (g.signed v) =
      g.energy v b b.start +
      b.volume (fun x => g.errors v e x + g.fields.cross (g.Z v) x) +
      b.edge (g.current v) :=
  h.regular.signed h.signed fun t ht z hz =>
    (h.frame t ht z hz).balance (h.col t ht z hz) (he t ht z hz)


end StripData

/-- A comparison with the actual column norm. -/
def reference (g : Graph) (v : Point → Col) (x : Point) :=
  base (g.q x) (g.Z v x) (fun i => g.Y v i x)

def squareZ (g : Graph) (v : Point → Col) (x : Point) :=
  g.fields.A x (g.Z v x) (g.Z v x)

/-- The signed compression term is replaced by a fixed favorable
coefficient c, retaining the two lower-order errors separately. -/
def damping (g : Graph) (v : Point → Col) (c : ℝ) (x : Point) :=
  g.central v x + c * (g.squareZ v x + g.squareY v x)

def compensation (g : Graph) (v : Point → Col) (L : ℝ) (x : Point) :=
  (2 * L^2 * Real.sqrt (g.fields.J x) + L * g.fields.J x) * g.squareZ v x +
    L * g.fields.J x * g.squareY v x

/-- Bounds on the coefficients in the differentiated spacing equation.
The transverse derivatives of J are allowed to be of order √J. -/
structure Compression (g : Graph) (c L : ℝ) (x : Point) : Prop where
  sign : (g.q x).ΛU (g.q x).R ≤ -c
  side : ∀ i, |g.d i x| ≤ L
  gradient : ∀ i, |partialD (.y i) g.fields.J x| ≤ L * Real.sqrt (g.fields.J x)
  normal : (g.q x).ΛU (g.q x).V - partialD .a g.fields.σ x ≤ L
  transverse : (g.q x).ΛU (g.q x).V - ∑ i, partialD (.y i) (g.d i) x ≤ L

namespace FrameC1

theorem squareZ (h : g.FrameC1 x) (hv : ColumnC1 v x) : ContDiffAt ℝ 1 (g.squareZ v) x :=
  (h.A.clm_apply (h.Z hv)).clm_apply (h.Z hv)

theorem reference (h : g.FrameC1 x) (hv : ColumnC1 v x) :
    ContDiffAt ℝ 1 (g.reference v) x := h.J.mul ((h.squareZ hv).add (h.squareY hv))

theorem damping (h : g.FrameC1 x) (hv : ColumnC1 v x) (c : ℝ) :
    ContinuousAt (g.damping v c) x :=
  (h.central hv).add (continuousAt_const.mul ((h.squareZ hv).add (h.squareY hv)).continuousAt)

theorem compensation (h : g.FrameC1 x) (hv : ColumnC1 v x) (L : ℝ) :
    ContinuousAt (g.compensation v L) x := by
  have hj := h.J.continuousAt
  exact (((continuousAt_const.mul hj.sqrt).add (continuousAt_const.mul hj)).mul
    (h.squareZ hv).continuousAt).add ((continuousAt_const.mul hj).mul (h.squareY hv).continuousAt)

theorem nonnegY (h : g.FrameC1 x) (v : Point → Col) : 0 ≤ g.squareY v x :=
  Finset.sum_nonneg (s := Finset.univ) (fun i _ => ConeSpeed.metric_nonneg h.state (g.Y v i x))

theorem nonnegZ (h : g.FrameC1 x) (v : Point → Col) : 0 ≤ g.squareZ v x :=
  ConeSpeed.metric_nonneg h.state _

theorem damping_nonneg (h : g.FrameC1 x) (hv : ColumnC1 v x)
    {c : ℝ} (hc : 0 ≤ c) (hν : 0 ≤ g.ν) (hd : 0 ≤ deriv g.cut (x (some 0))) :
    0 ≤ g.damping v c x :=
  add_nonneg ((h.smooth hv).regular.normal_nonneg hν hd (g.Z v x))
    (mul_nonneg hc (add_nonneg (h.nonnegZ v) (h.nonnegY v)))

/-- The dᵢ ∂ᵢJ terms cancel from the transverse compression, but not
from the normal production. Hence √J multiplies the Z square only. -/
theorem compare (h : g.FrameC1 x) (v : Point → Col) {c L : ℝ}
    (hj : 0 ≤ g.fields.J x) (he : g.spacingEquation x) (hc : g.Compression c L x) :
    g.damping v c x ≤ g.signed v x + g.compensation v L x := by
  have hy : (∑ i, g.d i x * partialD (.y i) g.fields.J x) ≤
      2 * L^2 * Real.sqrt (g.fields.J x) := by
    calc
      _ ≤ ∑ _i : Fin 2, L * (L * Real.sqrt (g.fields.J x)) := by
        apply Finset.sum_le_sum
        intro i _
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact mul_le_mul (hc.side i) (hc.gradient i) (abs_nonneg _)
          ((abs_nonneg _).trans (hc.side i))
      _ = _ := by rw [Fin.sum_univ_two]; ring
  have hn : g.fields.driftJ x ≤ -c + (2 * L^2 * Real.sqrt (g.fields.J x) +
      L * g.fields.J x) := by
    rw [normal_compression he]
    linarith only [hy, hc.sign, mul_le_mul_of_nonneg_left hc.normal hj]
  have ht : g.compression x ≤ -c + L * g.fields.J x := by
    rw [Graph.compression]
    linarith only [hc.sign, mul_le_mul_of_nonneg_left hc.transverse hj]
  rw [Graph.damping, Graph.signed, Graph.drift, Graph.compensation]
  change g.central v x + c * (g.squareZ v x + g.squareY v x) ≤ g.central v x -
    (g.fields.driftJ x * g.squareZ v x + g.compression x * g.squareY v x) + _
  linarith only [mul_le_mul_of_nonneg_right hn (h.nonnegZ v),
    mul_le_mul_of_nonneg_right ht (h.nonnegY v)]

end FrameC1

namespace StripData

theorem reference (h : StripData b g v) : b.Joint (g.reference v) :=
  Box.Joint.of_at fun t ht z hz =>
    ((h.frame t ht z hz).reference (h.col t ht z hz)).continuousAt

theorem damping (h : StripData b g v) (c : ℝ) : b.Joint (g.damping v c) :=
  Box.Joint.of_at fun t ht z hz => (h.frame t ht z hz).damping (h.col t ht z hz) c

theorem compensation (h : StripData b g v) (L : ℝ) : b.Joint (g.compensation v L) :=
  Box.Joint.of_at fun t ht z hz => (h.frame t ht z hz).compensation (h.col t ht z hz) L

end StripData

end Graph


/-! ## A periodic Cartesian solution on the regular strip -/

namespace Solution

open PressureRows (Chart D db dy)

structure Slab (b : Box) (q : Chart) (cut : ℝ → ℝ) : Prop where
  valid : b.On q.Valid
  cutoff : b.On (fun x => ContDiffAt ℝ 1 cut (x (some 0)))
  speed : b.On (fun x => ContDiffAt ℝ 2 q.e.speed (q.args x))
  vector : b.On (fun x => ContDiffAt ℝ 1 q.e.vector (q.args x))
  solution : ∀ i, Function.Periodic q.u (b.shift i)
  coordinate : ∀ i, Function.Periodic q.Φ (b.shift i)

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {ν : ℝ} {x : Point}

private theorem derivative_C1 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (a : E) : ContDiffAt ℝ 1 (D a f) z :=
  (hf.fderiv_right (m := 1) (by decide)).clm_apply (contDiffAt_const (c := a))

/-- C² regularity of the physical solution, the coordinate graph and
the speed suffices. Only one derivative of the polarization is needed. -/
theorem frame_C1 (h : q.Valid x) (hc : ContDiffAt ℝ 1 cut (x (some 0)))
    (hs : ContDiffAt ℝ 2 q.e.speed (q.args x))
    (hr : ContDiffAt ℝ 1 q.e.vector (q.args x)) (ν : ℝ) :
    (graph q cut ν).FrameC1 x ∧ Graph.ColumnC1 (column q) x := by
  have hu : ContDiffAt ℝ 1 q.U x := h.state_smooth.of_le (by decide)
  have hj : ContDiffAt ℝ 1 q.J x := derivative_C1 h.graph db
  have hk (i) : ContDiffAt ℝ 1 (q.K i) x := derivative_C1 h.graph (dy i)
  have hw (i) : ContDiffAt ℝ 1 (q.W i) x := derivative_C1 h.state_smooth (dy i)
  have hK : ContDiffAt ℝ 1 (fun z i => q.K i z) x := contDiffAt_pi.mpr hk
  have ha : ContDiffAt ℝ 1 q.args x := hu.prodMk hK
  have hΛ : ContDiffAt ℝ 1 (fun z => (q.frame z).Λ) x :=
    (hs.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)).comp x ha
  have hR : ContDiffAt ℝ 1 (fun z => (q.frame z).R) x := hr.comp x ha
  have hv : ContDiffAt ℝ 1 q.V x :=
    (hj.inv h.positive.ne').smul ((derivative_C1 h.state_smooth db).sub hR)
  have hm : ContDiffAt ℝ 1 (fun z => (q.frame z).M) x :=
    (((pencil_smooth _ h.ambient (q.args x).2).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp (f := q.args) x ha).sub
      (hΛ.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ State)))
  have hd (i : Fin 2) : ContDiffAt ℝ 1 (fun z => (q.frame z).D i) x :=
    ((symbol_smooth i.succ h.ambient).of_le (by simp)).comp x hu
  have hg : ContDiffAt ℝ 1 (fun z => (q.frame z).G) x :=
    (hm.clm_apply hv).add (ContDiffAt.sum (s := Finset.univ)
      (f := fun i z => (q.frame z).D i (q.W i z)) (fun i _ => (hd i).clm_apply (hw i)))
  have hσ : ContDiffAt ℝ 1 (fun z => (q.frame z).σ) x :=
    ((q.e.ℓ.contDiff.contDiffAt).comp x hg).neg
  have hΛU : ContDiffAt ℝ 0 (fun z => (q.frame z).ΛU) x :=
    (((hs.fderiv_right (m := 1) (by decide)).comp x ha).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inl ℝ State PressureRows.Slopes))).of_le (by simp)
  exact ⟨⟨h.ambient,hu,hK,hΛ,hj,hσ,hc,
    fun i => (derivative_C1 hs (PressureRows.axis i)).comp x ha,hv,hΛU,hR⟩,
    ⟨hj,hk,hv,hw⟩⟩

private theorem D_periodic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {p : Point} (a : Point) (h : Function.Periodic f p) :
    Function.Periodic (D a f) p := by
  intro z
  have he : (fun x => f (x+p)) = f := funext h
  rw [D, ← fderiv_comp_add_right p, he]
  rfl

namespace Slab

theorem periodic_U (h : Slab b q cut) (i : Fin 2) : Function.Periodic q.U (b.shift i) := by
  intro z
  have hl : PressureRows.label (b.shift i) = 0 := b.shift_label i
  have he : q.graph (z + b.shift i) = q.graph z + b.shift i := by
    rw [Chart.graph, Chart.graph, h.coordinate i, map_add, hl, add_zero, add_right_comm]
  rw [Chart.U, Chart.U, he, h.solution i]

theorem periodic_data (h : Slab b q cut) (i : Fin 2) :
    Function.Periodic q.data (b.shift i) := by
  intro z
  have hu := h.periodic_U i
  have hj : q.J (z + b.shift i) = q.J z := D_periodic db (h.coordinate i) z
  have hk (j) : q.K j (z + b.shift i) = q.K j z := D_periodic (dy j) (h.coordinate i) z
  have hw (j) : q.W j (z + b.shift i) = q.W j z := D_periodic (dy j) hu z
  simp only [Chart.data, Chart.V, Chart.args, hj, hk, hw, hu z, D_periodic db hu z]

theorem periodic_frame (h : Slab b q cut) (i : Fin 2) :
    Function.Periodic q.frame (b.shift i) := fun z =>
  congrArg q.e.frame (h.periodic_data i z)

theorem periodic_column (h : Slab b q cut) (i : Fin 2) :
    Function.Periodic (column q) (b.shift i) := fun z =>
  congrArg data (h.periodic_data i z)

theorem frame (h : Slab b q cut) (ν : ℝ) : b.On (graph q cut ν).FrameC1 :=
  fun t ht z hz => (frame_C1 (h.valid t ht z hz) (h.cutoff t ht z hz)
    (h.speed t ht z hz) (h.vector t ht z hz) ν).1

theorem original (h : Slab b q cut) (ν : ℝ) :
    Graph.StripData b (graph q cut ν) (column q) where
  frame := h.frame ν
  col := fun t ht z hz => (frame_C1 (h.valid t ht z hz) (h.cutoff t ht z hz)
    (h.speed t ht z hz) (h.vector t ht z hz) ν).2
  paired := h.periodic_frame
  matched := h.periodic_column

theorem original_balance (h : Slab b q cut) (ν : ℝ) :
    b.On (fun z => (graph q cut ν).balance (column q) z (source (q.frame z))) :=
  fun t ht z hz => balance (h.valid t ht z hz) ((h.cutoff t ht z hz).differentiableAt le_rfl)
    ν (h.speed t ht z hz)


/-- Exact integrated balance for the original, uncommuted rows. The
periodicity hypotheses refer only to the physical solution and Φ. -/
theorem integrated (h : Slab b q cut) (ν : ℝ) :
    let g := graph q cut ν
    let v := column q
    g.energy v b b.stop + b.volume (g.signed v) =
      g.energy v b b.start +
      b.volume (fun x => g.errors v (fun z => source (q.frame z)) x +
        g.fields.cross (g.Z v) x) + b.edge (g.current v) :=
  (h.original ν).identity (e := fun z => source (q.frame z)) (h.original_balance ν)

end Slab
end Solution

namespace Graph

variable {g : Graph} {v : Point → Col} {x : Point} {b : Box} {e : Point → Errors}

namespace FrameC1

theorem test (h : g.FrameC1 x) : ContDiffAt ℝ 1 g.fields.test x :=
  (contDiffAt_const (c := ContinuousLinearMap.id ℝ State)).sub (h.m.smul (g := g.fields.M) h.M)

theorem cross (h : g.FrameC1 x) (hv : ColumnC1 v x) :
    ContinuousAt (g.fields.cross (g.Z v)) x := by
  have hz := h.Z hv
  have hz' := hz.sub (h.test.clm_apply hz)
  have hy (i : Fin 2) := ((h.D i).of_le (show (0 : WithTop ℕ∞) ≤ 1 by simp)).clm_apply
    (partial0 (.y i) hz)
  have ha := (h.A.clm_apply hz').of_le (show (0 : WithTop ℕ∞) ≤ 1 by simp)
  unfold Fields.cross
  simp only [Fin.sum_univ_two]
  exact (continuousAt_const.mul h.J.continuousAt).mul
    (((ha.clm_apply (hy 0)).add (ha.clm_apply (hy 1))).continuousAt)

end FrameC1

theorem StripData.errors (h : StripData b g v)
    (he : b.On (fun z => g.balance v z (e z))) : b.Joint (g.errors v e) := by
  have hc : b.Joint (g.fields.cross (g.Z v)) :=
    Box.Joint.of_at fun t ht z hz => (h.frame t ht z hz).cross (h.col t ht z hz)
  have hj := (h.regular.total.add h.signed).sub hc
  apply ContinuousOn.congr hj
  intro p hp
  exact eq_sub_of_add_eq ((h.frame _ hp.1 _ hp.2).balance (h.col _ hp.1 _ hp.2)
    (he _ hp.1 _ hp.2)).symm

end Graph

end MHDFourCusp.MHD.PressureEnergy
end

