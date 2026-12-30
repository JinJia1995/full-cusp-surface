import MHDFourCusp.PressureLeading
import TopTest

/-!
# The top-order MHD current

At the last order the transverse variable must be Bᵢ = Yᵢ - (kᵢ/J)R.
We instantiate the corrected-column identity with actual pressure
derivatives. Its source has no derivative of order |α|+1. The signed
term carrying the number of time letters is kept separate.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (Chart)
open PressureEnergy (Col Errors Dir Flux Box partialD line along_line vec)
open scoped ContDiff

def residual : Q →L[ℝ] State :=
  (ContinuousLinearMap.fst ℝ State PressureRows.Bundle).comp (Frame.H (Fin 2) State)

namespace Top

def base (q : Chart) := PressureEnergy.Solution.graph q (fun _ => 0) 0

def c (q : Chart) (x : Point) := (base q).c x

def A (q : Chart) (x : Point) := metric (q.U x)

def Z (q : Chart) (α : Word) := (base q).Z (field q α)

def B (q : Chart) (α : Word) (i : Fin 2) (x : Point) :=
  Corrected.B (c q x) (field q α x) i

def matrix (q : Chart) (j : Dir) (x : Point) := ColumnFlux.matrix (c q x) (A q x) j

def current (q : Chart) (α : Word) : Flux := fun j x =>
  matrix q j x (Z q α x) (Z q α x) +
  ∑ i, matrix q j x (B q α i x) (B q α i x)

def normSq (q : Chart) (α : Word) (x : Point) :=
  A q x (Z q α x) (Z q α x) + ∑ i, A q x (B q α i x) (B q α i x)

theorem density (q : Chart) (α : Word) (x : Point) :
    current q α .t x = q.J x * normSq q α x := by
  simp only [current, matrix, ColumnFlux.matrix_time, normSq, mul_add, Finset.mul_sum]
  rfl

theorem along (q : Chart) (α : Word) (x : Point) (j : Dir) :
    (fun s => current q α j (line x j s)) =
      ColumnFlux.totalFlux ((base q).curve (field q α) x) ((base q).S x) j := rfl

def frozen (q : Chart) (α : Word) (x : Point) :=
  StripNorm.Frozen.pieces (symbols q.e) none normalIndex sideIndex
    (state q x,gradient (state q) x) (field q α x)

def dJ (q : Chart) (x : Point) (j : Dir) := partialD j q.J x
def dR (q : Chart) (x : Point) (j : Dir) := partialD j (fun z => (q.frame z).R) x

end Top

variable {q : Chart} {x : Point} {α : Word}

namespace Smooth
open Top

variable (h : Smooth q x)
include h

theorem frame : (base q).FrameC1 x :=
  (PressureEnergy.Solution.frame_C1 h.valid (cut := fun _ => 0)
    contDiffAt_const (h.speed.of_le (by decide)) (h.vector.of_le (by simp)) 0).1

theorem zero_pair (L : State →L[ℝ] ℝ) (π : Q →L[ℝ] State)
    (he : ∀ᶠ y in 𝓝 x, L (π (state q y)) = 0) (α : Word) :
    L (π (jet α (state q) x)) = 0 :=
  (jet_linear h.packed (L.comp π) α).symm.trans
    ((jet_congr (g := fun _ => (0:ℝ)) he α).self_of_nhds.trans (jet_zero α))

theorem gauge_V (α : Word) : q.e.ℓ (field q α x).v = 0 :=
  h.zero_pair q.e.ℓ residual (h.valid.germ.mono (fun _ hp => hp.residual)) α

theorem gauge_W (α : Word) (i : Fin 2) : q.e.ℓ ((field q α x).w i) = 0 := by
  apply h.zero_pair q.e.ℓ (transverseState i) _ α
  have hz : PressureRows.label (PressureRows.dy i) = 0 := by
    change Cartesian.e (some i.succ) (some 0) = 0
    simp [Cartesian.e]
  exact (h.valid.gauge (PressureRows.dy i)).mono fun _ he => he.trans hz

theorem ratio (α : Word) (i : Fin 2) :
    (field q α x).k i / q.J x = -q.e.ℓ (B q α i x) :=
  Corrected.recover_ratio (c q x) _ i h.valid.base.normalized h.valid.base.residual
    (h.gauge_W α i)

theorem B_regular (α : Word) (i : Fin 2) : ContDiffAt ℝ 1 (B q α i) x :=
  (h.frame.Y (h.regular_column α) i).sub
    (((h.regular_column α).k i |>.div h.frame.J h.valid.positive.ne').smul h.frame.R)

theorem principal (j : Dir) :
    ContDiffAt ℝ 1 (fun z => ColumnFlux.principal (c q z) j) x := by
  cases j with
  | t => exact h.frame.J.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ State))
  | a => exact ((h.frame.J.mul h.frame.drift).smul
      (contDiffAt_const (c := ContinuousLinearMap.id ℝ State))).add h.frame.M
  | y i => exact h.frame.J.smul (h.frame.D i)

theorem matrix_reg (j : Dir) : ContDiffAt ℝ 1 (matrix q j) x := by
  refine (h.frame.form j).congr_of_eventuallyEq ?_
  filter_upwards [h.valid_germ] with z hz
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hu : (base q).fields.U z ∈ Ω := hz.ambient
  have ht : (base q).fields.test z v = v := by
    rw [PressureEnergy.Fields.test, PressureEnergy.H_apply]
    change v - ((0 : ℝ) * 0) • _ = v
    simp
  unfold matrix
  cases j with
  | t => rw [ColumnFlux.matrix_time, PressureEnergy.Fields.flux_t, ht]; rfl
  | a => rw [ColumnFlux.matrix_normal, PressureEnergy.Fields.flux_a _ hu, ht]; rfl
  | y i => rw [ColumnFlux.matrix_transverse, PressureEnergy.Fields.flux_y _ hu]; rfl

theorem regular_current (α : Word) (j : Dir) : ContDiffAt ℝ 1 (current q α j) x := by
  have hz := h.frame.Z (h.regular_column α)
  have hb := h.B_regular α
  have hm := h.matrix_reg j
  exact ((hm.clm_apply hz).clm_apply hz).add
    (ContDiffAt.sum (s := Finset.univ) (f := fun i y => matrix q j y (B q α i y) (B q α i y))
      fun i _ => (hm.clm_apply (hb i)).clm_apply (hb i))

theorem top_frame (α : Word) :
    ColumnFlux.Frame (c q x) ((base q).curve (field q α) x) (A q x) ((base q).S x) where
  center j := by unfold PressureEnergy.Graph.S; rw [PressureEnergy.line_zero]; rfl
  symm := metric_comm _
  normal v w := (metric_comm _ _ _).trans (PressureEnergy.normal_adj h.valid.ambient w v)
  transverse i v w := (metric_comm _ _ _).trans (symbol_adj i.succ h.valid.ambient w v)
  diff j := along_line (F := matrix q j) ((h.matrix_reg j).differentiableAt le_rfl) j

/-- The top-order test with zero geometric contribution records just
the Z and Bᵢ energy. The cutoff may be inserted pointwise. -/
def tested (hn : 2 ≤ α.length) (χ : ℝ) : TopTest.Jet (Fin 2) State where
  c := c q x
  u := field q α x
  x := PressureEnergy.Graph.diff (field q α) x
  e := source q α x
  δ := (base q).change x
  b := (base q).curve (field q α) x
  dR := dR q x
  dJ := dJ q x
  A := A q x
  S := (base q).S x
  p := α.count none
  L := Top.frozen q α x
  F := pieces (fine (remainder q α x))
  χ := χ
  geo := 0
  geoRate := 0
  raw := h.raw α
  positive := h.valid.positive
  kernel := h.valid.base.eigen
  polar i := (h.valid.slope i).2
  curves := (h.frame.smooth (h.regular_column α)).realizes
  derivR j := (along_line (h.valid.R_D 0).diff j).hasDerivAt
  derivJ j := (along_line (h.valid.J_D 0).diff j).hasDerivAt
  normR := h.valid.base.normalized
  normV := h.valid.base.residual
  normW := h.gauge_W α
  split := by
    have he : Top.dJ q x .t = step none q.J x :=
      PressureEnergy.partial_eq (h.valid.J_D 0).diff .t
    rw [he]
    exact h.split_corrected hn
  frame := h.top_frame α
  pos := ConeSpeed.metric_nonneg h.valid.ambient
  geoPos := le_rfl

end Smooth

end MHDFourCusp.MHD.PressureWord
end

