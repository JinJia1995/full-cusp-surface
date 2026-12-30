import MHDFourCusp.PressureSymbols
import MHDFourCusp.IntegratedPressure
import LabelSource
import RoughGerm

/-!
# The pressure equation as an operator on the first derivatives

The argument of the symbol is (U,(J,K),(V,W)). The output keeps the
spacing row and the two triples (V,compatibility,K) and (0,W,K).
The K equations occur twice so both upstream projections apply without
changing bases. The equations themselves are those obtained by
differentiating the Cartesian MHD system.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (Eigen Chart Data)
open PressureEnergy (Col Errors)
open scoped ContDiff

abbrev H := Cusp.Normal.State (Fin 2) State
abbrev Block := StripNorm.Frozen.Output (Fin 2) State
abbrev Rows := ℝ × Block × Block


def index := StripNorm.direction (none : Index) normalIndex sideIndex


def assemble (e : Errors) : Rows := (e.j,(e.v,e.compat,e.k),0,e.w,e.k)
def extract (r : Rows) : Errors := ⟨⟨r.1,r.2.1.2.2,r.2.1.1,r.2.2.2.1⟩,r.2.1.2.1⟩

theorem extract_assemble (e : Errors) : extract (assemble e) = e := rfl

-- The same symbols are also used by the terminal graph, independently
-- of this operator and the integrated multiplier.

def operator (b : Eigen) (z : Q) : Grad Q →L[ℝ] Rows :=
  (StripNorm.Frozen.labelOperator (symbols b) none normalIndex sideIndex z).prod
    ((StripNorm.Frozen.op (symbols b) none normalIndex sideIndex z).prod
      (StripNorm.Frozen.roughOperator (symbols b) none normalIndex sideIndex z))

def forcing (b : Eigen) (z : Q) : Rows :=
  (StripNorm.Frozen.labelForcing (symbols b) z, StripNorm.Frozen.forcing (symbols b) z,
    StripNorm.Frozen.roughForcing (symbols b) z)

theorem operator_apply (b : Eigen) (z : Q) (ξ : Grad Q) :
    operator b z ξ =
      assemble (StripNorm.rowError ((symbols b).coeff z)
        (fun j => StripNorm.column (ξ (index j)))) := rfl

variable {b : Eigen} {q : Chart} {z : Q} {x : Point}

theorem symbol_regular (hu : z.1 ∈ Ω)
    (hs : ContDiffAt ℝ ∞ b.speed (Normal.Symbols.uk z))
    (hr : ContDiffAt ℝ ∞ b.vector (Normal.Symbols.uk z)) :
    (symbols b).RegularAt z where
  R := hr
  Λ := hs
  M := (pencil_smooth z.1 hu z.2.1.2).sub
    (hs.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ State)))
  D i := symbol_smooth i.succ hu

theorem forcing_smooth (hs : (symbols b).RegularAt z) :
    ContDiffAt ℝ ∞ (forcing b) z :=
  (StripNorm.Frozen.labelForcing_smooth hs).prodMk
    ((StripNorm.Frozen.forcing_smooth hs).prodMk (StripNorm.Frozen.roughForcing_smooth hs))

theorem op_smooth (hs : (symbols b).RegularAt z) :
    ContDiffAt ℝ ∞ (operator b) z := by
  apply operator_smooth
  let w : StripNorm.Frozen.Site Index (Fin 2) State := (z,0)
  exact (StripNorm.Frozen.labelPrincipal_smooth (w := w) hs none normalIndex sideIndex).prodMk
    ((StripNorm.Frozen.principal_smooth (w := w) hs none normalIndex sideIndex).prodMk
      (StripNorm.Frozen.roughPrincipal_smooth (w := w) hs none normalIndex sideIndex))

theorem coeff_eq (b : Eigen) (p : Data) :
    (symbols b).coeff (pack p) = (b.frame p).coeff := rfl

/-- The model derivative in the state direction agrees with that of
the actual pencil. Both keep the two slope components fixed. -/
theorem model_eq (p : Data) (hu : p.U ∈ Ω) (hs : b.Regular (p.U,p.K)) :
    (symbols b).model (pack p) = (b.frame p).model := by
  have hd : ((symbols b).model (pack p)).MU = (b.frame p).model.MU := by
    apply ContinuousLinearMap.ext
    intro u
    let v : Data := ⟨u,0,0,0,0⟩
    have hm := (hs.matrix_D (q := p) hu v).value
    change (fderiv ℝ b.M (p.U,p.K)) (u,0) = (b.frame p).MU u
    change (fderiv ℝ b.M (p.U,p.K)) (u,0) = (b.frame p).M' v at hm
    have hz (i) : v.K i • (b.frame p).C i = 0 := by
      apply ContinuousLinearMap.ext
      intro a
      simp [v]
    rw [PressureRows.Frame.M', Finset.sum_eq_zero (fun i _ => hz i), sub_zero] at hm
    exact hm
  unfold Normal.Symbols.model PressureRows.Frame.model
  congr 1

theorem forcing_eq (p : Data) (hu : p.U ∈ Ω) (hs : b.Regular (p.U,p.K)) :
    forcing b (pack p) = assemble (PressureEnergy.source (b.frame p)) := by
  let w := b.frame p
  unfold forcing StripNorm.Frozen.roughForcing StripNorm.Frozen.forcing
    StripNorm.Frozen.waveForcing StripNorm.Frozen.labelForcing
  simp only [coeff_eq, model_eq p hu hs]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl (Prod.ext ?_ rfl)))
  · change Normal.sourceV w.coeff w.model - w.remainder w.F • w.R +
      w.J • w.turn (fun i => w.remainder (w.W i)) = w.sourceV
    rw [PressureRows.Frame.sourceV, w.QV_eq]
  · funext i
    change -(w.MU (w.W i) w.V) - w.change (w.W i) -
      w.remainder (w.W i) • w.F = - (w.MU (w.W i) w.V + w.change (w.W i)) -
        w.remainder (w.W i) • w.F
    abel


theorem vec_eq (j : PressureEnergy.Dir) : PressureEnergy.vec j = Cartesian.e (index j) := by
  cases j <;> rfl

/-- Coordinate derivatives of the four slots can be read off from one
derivative of the packed state. -/
theorem column_diff {f : Point → Q} (hf : DifferentiableAt ℝ f x)
    (j : PressureEnergy.Dir) :
    PressureEnergy.Graph.diff (fun z => StripNorm.column (f z)) x j =
      StripNorm.column (gradient f x (index j)) := by
  have hd := hf.hasFDerivAt.snd
  have hj := hd.fst.fst
  have hk := hd.fst.snd
  have hv := hd.snd.fst
  have hw := hd.snd.snd
  have hp (i : Fin 2) := (ContinuousLinearMap.proj i : PressureRows.Slopes →L[ℝ] ℝ)
    |>.hasFDerivAt.comp x hk
  have hq (i : Fin 2) := (ContinuousLinearMap.proj i : PressureRows.Bundle →L[ℝ] State)
    |>.hasFDerivAt.comp x hw
  have h₁ : PressureEnergy.partialD j (fun z => (f z).2.1.1) x =
      (gradient f x (index j)).2.1.1 := by
    rw [PressureEnergy.partial_eq hj.differentiableAt, hj.fderiv, vec_eq]
    rfl
  have h₂ (i) : PressureEnergy.partialD j (fun z => (f z).2.1.2 i) x =
      (gradient f x (index j)).2.1.2 i := by
    refine (PressureEnergy.partial_eq (hp i).differentiableAt j).trans ?_
    rw [(hp i).fderiv, vec_eq]
    rfl
  have h₃ : PressureEnergy.partialD j (fun z => (f z).2.2.1) x =
      (gradient f x (index j)).2.2.1 := by
    rw [PressureEnergy.partial_eq hv.differentiableAt, hv.fderiv, vec_eq]
    rfl
  have h₄ (i) : PressureEnergy.partialD j (fun z => (f z).2.2.2 i) x =
      (gradient f x (index j)).2.2.2 i := by
    refine (PressureEnergy.partial_eq (hq i).differentiableAt j).trans ?_
    rw [(hq i).fderiv, vec_eq]
    rfl
  simp only [PressureEnergy.Graph.diff, StripNorm.column,h₁,h₂,h₃,h₄]

theorem row_eq {c : PressureEnergy.Coeff} {v : PressureEnergy.Dir → Col} {e : Errors}
    (h : Column.Raw c v e) : StripNorm.rowError c v = e := by
  unfold StripNorm.rowError
  rw [h.j, funext h.k, h.v, funext h.w, funext h.compat]

theorem state_diff (h : q.Valid x) : DifferentiableAt ℝ (state q) x :=
  (h.U_D' 0).diff.prodMk (((h.J_D 0).diff.prodMk
    (PressureRows.HasD.pi (h.K_D 0)).diff).prodMk
    ((h.V_D 0).diff.prodMk (differentiableAt_pi.mpr fun i => (h.W_D 0 i).diff)))

/-- The uncommuted equation has no extra reference solution. It holds
for every ordinary Cartesian MHD solution in a valid pressure chart. -/
theorem equation (h : q.Valid x) :
    operator q.e (state q x) (gradient (state q) x) = forcing q.e (state q x) := by
  have h₀ := PressureEnergy.Solution.raw_column h (fun _ => 0) 0
  have hn : Column.Raw ((symbols q.e).coeff (state q x))
      (PressureEnergy.Graph.diff (fun z => StripNorm.column (state q z)) x)
      (PressureEnergy.source (q.frame x)) := h₀
  have hd := funext (column_diff (state_diff h))
  rw [hd] at hn
  rw [operator_apply, row_eq hn]
  exact (forcing_eq (q.data x) h.ambient h.eigen).symm

/-- The time coefficient is constant except for the factor J on V. -/
theorem time_column (b : Eigen) (z w : Q) :
    operator b z (Pi.single none w) =
      (w.2.1.1, (z.2.1.1 • w.2.2.1,0,w.2.1.2), 0,w.2.2.2,w.2.1.2) := by
  rw [operator_apply]
  simp [assemble, StripNorm.rowError, index, StripNorm.direction, normalIndex, sideIndex,
    StripNorm.column, Column.Coeff.s, Column.Coeff.D₀, Column.Coeff.along, Pi.single_apply]
  exact ⟨rfl,rfl⟩


namespace Smooth
variable (h : Smooth q x)
include h

theorem regular : (symbols q.e).RegularAt (state q x) :=
  symbol_regular h.valid.ambient h.speed h.vector

theorem commute_rows (α : Word) :
    operator q.e (state q x) (gradient (jet α (state q)) x) =
      error α (operator q.e) (forcing q.e) (state q) x :=
  differentiated h.packed (op_smooth h.regular)
    (h.valid_germ.mono (fun _ hh => equation hh)) α

end Smooth

end MHDFourCusp.MHD.PressureWord
end
