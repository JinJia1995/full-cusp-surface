import TopMatch
import SmoothRows

/-!
# The three local maps from the uncommuted equations

At one point retain both the value and all first derivatives of the
graph. Put the source and the principal part on opposite sides of a
subtraction. Only the state coordinates (V,W) of the value vary in
the derivative defining L. In particular this derivative never hits
the first derivatives on which the principal matrices act.
-/
namespace Cusp.StripNorm.Frozen
open Frame Normal Column Chain
open scoped ContDiff
noncomputable section

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Symbols ι E} {t a : κ} {y : ι → κ}

abbrev Site (κ ι E : Type*) := Q ι E × (κ → Q ι E)
abbrev Output (ι E : Type*) := E × (ι → E) × (ι → ℝ)

def forcing (b : Symbols ι E) (z : Q ι E) : Output ι E :=
  let c := b.coeff z
  let m := b.model z
  let F := c.R + c.J • c.V
  (sourceV c m - sigmaU c m F • c.R +
    c.J • (∑ i, sigmaU c m (m.W i) • c.Ri i),
   fun i => m.RU (m.W i),
   fun i => m.L (m.W i) - c.J * sigmaU c m (m.W i))

def slopes (t a : κ) (y : ι → κ) (w : Site κ ι E) (ν : Dir ι) :=
  column (w.2 (direction t a y ν))

def principal (b : Symbols ι E) (t a : κ) (y : ι → κ) (w : Site κ ι E) : Output ι E :=
  let g := rowError (b.coeff w.1) (slopes t a y w)
  (g.v,g.compat,g.k)

def residual (b : Symbols ι E) (t a : κ) (y : ι → κ) (w : Site κ ι E) :=
  forcing b w.1 - principal b t a y w

variable [Fintype κ]

def injectState (κ ι E : Type*) [Fintype κ] [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] : State ι E →L[ℝ] Site κ ι E :=
  (embed ι E).prod 0

def linear (b : Symbols ι E) (t a : κ) (y : ι → κ) (w : Site κ ι E) :
    State ι E →L[ℝ] Output ι E :=
  (fderiv ℝ (residual b t a y) w).comp (injectState κ ι E)

theorem linear_apply (b : Symbols ι E) (t a : κ) (y : ι → κ) (w : Site κ ι E)
    (h : State ι E) :
    linear b t a y w h = fderiv ℝ (residual b t a y) w ((0,0,h),0) := rfl

def pieces (b : Symbols ι E) (t a : κ) (y : ι → κ) (w : Site κ ι E)
    (u : Data ι E) : Coupling.Pieces ι E :=
  let out := linear b t a y w (u.v,u.w)
  ⟨out.1,out.2.1,out.2.2⟩

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

def site (e : κ → D) (q : D → Q ι E) (x : D) : Site κ ι E :=
  (q x, fun i => directional e i q x)

def rows (e : κ → D) (t a : κ) (y : ι → κ) (b : Symbols ι E)
    (q r : D → Q ι E) (x : D) (α : List κ) :=
  pieces b t a y (site e q x) (column (mixed e α (q-r) x))

omit [Fintype κ] in
theorem principal_site (e : κ → D) (t a : κ) (y : ι → κ) (b : Symbols ι E)
    (q : D → Q ι E) (x : D) :
    let g := rowError (b.coeff (q x)) (fun ν => column (directional e (direction t a y ν) q x))
    principal b t a y (site e q x) = (g.v,g.compat,g.k) := rfl

end
end Cusp.StripNorm.Frozen
