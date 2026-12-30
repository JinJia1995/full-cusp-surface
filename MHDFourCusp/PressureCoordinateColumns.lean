import MHDFourCusp.PressureSymbols
import ValueRate

/-!
# Cartesian columns from the pressure traces

All four Cartesian columns are read at the image of a single
pressure event. The longitudinal column is the only quotient by J.
The time and transverse columns acquire multiples of that quotient
when passing back to Cartesian coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set Filter Topology
open PressureRows (Chart D db dy)
open scoped ContDiff

variable {q : Chart} {T : ℝ} {w : Q}

open Divergence (dt)

def graphSpeed (q : Chart) (w : Q) : ℝ :=
  q.e.speed (w.1,w.2.1.2) - w.2.1.1 * ((symbols q.e).coeff w).σ

theorem graphSpeed_cont (hr : (symbols q.e).RegularAt w) :
    ContinuousAt (graphSpeed q) w := by
  have hl : ContinuousAt (fun p : Q => (p.1,p.2.1.2)) w :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst.snd
  exact (hr.Λ.continuousAt.comp hl).sub
    (hr.smooth.J.continuousAt.mul hr.smooth.σ.continuousAt)

theorem cartesian_time {x : Point} (h : Smooth q x) :
    D dt q.u (q.graph x) =
      (jet [none] (state q) x).1 - graphSpeed q (state q x) • D db q.u (q.graph x) := by
  have he : (jet [none] (state q) x).1 = D dt q.U x :=
    (jet_linear h.packed (ContinuousLinearMap.fst ℝ State _) [none]).symm
  have hh : D dt q.Φ x = graphSpeed q (state q x) := h.valid.germ.self_of_nhds.values.1
  rw [he,Chart.U_D (h.valid.graph.differentiableAt (by decide))
    (h.valid.solution.differentiableAt (by decide)),PressureRows.label_t,
    sub_zero,hh,add_sub_cancel_right]

theorem cartesian_side {x : Point} (h : Smooth q x) (j : Fin 2) :
    D (dy j) q.u (q.graph x) =
      q.W j x - q.K j x • D db q.u (q.graph x) := by
  rw [Chart.W,Chart.K,Chart.U_D (h.valid.graph.differentiableAt (by decide))
    (h.valid.solution.differentiableAt (by decide)),PressureRows.label_y,
    sub_zero,add_sub_cancel_right]

def columns (t b : State) (y : Fin 2 → State) : Point →L[ℝ] State :=
  (Cartesian.time 2).smulRight t + (Cartesian.longitudinal 2).smulRight b +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Index => ℝ)
      (sideIndex 0)).smulRight (y 0) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Index => ℝ)
      (sideIndex 1)).smulRight (y 1)

theorem columns_apply (t b : State) (y : Fin 2 → State) (p : Point) :
    columns t b y p = p none • t + p normalIndex • b +
      p (sideIndex 0) • y 0 + p (sideIndex 1) • y 1 := rfl

theorem columns_eq (f : Point →L[ℝ] State) :
    columns (f dt) (f db) (fun j => f (dy j)) = f := by
  apply ContinuousLinearMap.ext
  intro p
  have hp : p none • dt + p normalIndex • db + p (sideIndex 0) • dy 0 +
      p (sideIndex 1) • dy 1 = p := by
    funext k
    cases k with
    | none => simp [dt,db,dy,Divergence.dx,Cartesian.e]
    | some i =>
      fin_cases i <;> simp [normalIndex,sideIndex,dt,db,dy,Divergence.dx,
        Cartesian.e,Pi.single_apply,Fin.ext_iff]
  rw [columns_apply,← map_smul,← map_smul,← map_smul,← map_smul,← map_add,
    ← map_add,← map_add,hp]

theorem limit_columns {f : ℝ → Point →L[ℝ] State} {t b : State} {y : Fin 2 → State}
    (ht : Tendsto (fun s => f s dt) (𝓝[<] T) (𝓝 t))
    (hb : Tendsto (fun s => f s db) (𝓝[<] T) (𝓝 b))
    (hy : ∀ j, Tendsto (fun s => f s (dy j)) (𝓝[<] T) (𝓝 (y j))) :
    Tendsto f (𝓝[<] T) (𝓝 (columns t b y)) := by
  let F := ContinuousLinearMap.smulRightL ℝ Point State
  let P (i : Index) : Point →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h₁ := (F (P none)).continuous.continuousAt.tendsto.comp ht
  have h₂ := (F (P normalIndex)).continuous.continuousAt.tendsto.comp hb
  have h₃ (i) := (F (P (sideIndex i))).continuous.continuousAt.tendsto.comp (hy i)
  exact (((h₁.add h₂).add (h₃ 0)).add (h₃ 1)).congr'
    (Eventually.of_forall fun s => columns_eq (f s))

def pole (q : Chart) (w v : Q) : State :=
  (-v.2.1.1)⁻¹ • q.e.vector (w.1,w.2.1.2)

/-- The characteristic covector has longitudinal component one. -/
def conormal (q : Chart) (w : Q) : Point →L[ℝ] ℝ :=
  Cartesian.longitudinal 2 - q.e.speed (w.1,w.2.1.2) • Cartesian.time 2 -
    w.2.1.2 0 • ContinuousLinearMap.proj (sideIndex 0) -
    w.2.1.2 1 • ContinuousLinearMap.proj (sideIndex 1)

theorem conormal_apply (q : Chart) (w : Q) (x : Point) :
    conormal q w x = x normalIndex - q.e.speed (w.1,w.2.1.2) * x none -
      w.2.1.2 0 * x (sideIndex 0) - w.2.1.2 1 * x (sideIndex 1) := rfl

theorem conormal_db (q : Chart) (w : Q) : conormal q w db = 1 := by
  simp [conormal_apply,normalIndex,sideIndex,db,Divergence.dx,Cartesian.e,Pi.single_apply]

def poleMatrix (q : Chart) (w v : Q) : Point →L[ℝ] State :=
  (conormal q w).smulRight (pole q w v)

theorem poleMatrix_eq (q : Chart) (w v : Q) :
    columns ((-q.e.speed (w.1,w.2.1.2)) • pole q w v) (pole q w v)
      (fun j => (-w.2.1.2 j) • pole q w v) = poleMatrix q w v := by
  apply ContinuousLinearMap.ext
  intro x
  rw [columns_apply,poleMatrix,ContinuousLinearMap.smulRight_apply,conormal_apply]
  simp only [smul_smul,← add_smul]
  congr 1
  ring

end MHDFourCusp.MHD.PressureWord.Sobolev
end
