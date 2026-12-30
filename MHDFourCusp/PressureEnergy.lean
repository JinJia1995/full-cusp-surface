import MHDFourCusp.PressureMultiplier
import MHDFourCusp.PressureChart
import TransportFlux
import PolarPair

/-!
# From the MHD pressure rows to the column energy

We use the actual graph coefficients, including σ = -ℓ G. The
undifferentiated pressure rows give the raw column system by substitution.
After commutation only the sources change. The column calculation below
therefore accepts general raw sources and differentiates the actual
columns with their varying coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy
open Cusp
open PressureRows (Frame)

abbrev Col := Column.Data (Fin 2) State
abbrev Coeff := Column.Coeff (Fin 2) State
abbrev Errors := Column.Errors (Fin 2) State
abbrev Change := Column.Change (Fin 2) State

def coeff (q : Frame) : Coeff :=
  ⟨q.J, q.σ, q.d, q.M, q.D, q.R, q.RK, q.V, q.ℓ⟩

def data (v : PressureRows.Data) : Col := ⟨v.J, v.K, v.V, v.W⟩

def source (q : Frame) : Errors :=
  ⟨⟨q.sourceJ, q.sourceK, q.sourceV, q.sourceW⟩, fun i => q.RU (q.W i)⟩

def rows (s b : PressureRows.Data) (y : Fin 2 → PressureRows.Data) : Dir → Col
  | .t => data s
  | .a => data b
  | .y i => data (y i)

/-- The compatibility and mixed derivative identities are supplied by
the pressure equations. No source formula is assumed. -/
theorem raw {q : Frame} {φ : ℝ} {s b : PressureRows.Data} {y : Fin 2 → PressureRows.Data}
    (e : PressureRows.Equations q φ s b y) :
    Column.Raw (coeff q) (rows s b y) (source q) :=
  ⟨e.principal.J, e.principal.K, e.principal.V, e.principal.W,
    e.principal.compatibility, e.Kb, e.Ky, e.Wy⟩

/-- The cutoff condition is independent of which simple eigenvalue
was used to normalize the pressure coordinate. -/
theorem frame_small {q : Frame} (hu : q.U ∈ Ω)
    (ha : ∀ j, axis q.U j ≤ 2) (hk : ∀ i, |q.K i| ≤ 1)
    (hR : q.M q.R = 0) (hℓ : q.ℓ q.R = 1)
    {ν δ c : ℝ} (hν : 0 ≤ ν) (hc : |c| ≤ 2*δ) (hs : ν * δ ≤ 1/48) :
    |ν * c| * bound q.U q.K q.Λ ≤ 1/2 := by
  have hr : q.R ≠ 0 := by
    intro he
    simp [he] at hℓ
  exact small_cutoff hu ha hk hr hR hν hc hs

def base (q : Frame) (z : State) (Y : Fin 2 → State) :=
  q.J * (metric q.U z z + ∑ i, metric q.U (Y i) (Y i))

def density (q : Frame) (m : ℝ) (z : State) (Y : Fin 2 → State) :=
  q.J * (metric q.U z (H q.U q.K q.Λ m z) + ∑ i, metric q.U (Y i) (Y i))

/-- The energy of all three state columns remains comparable when J
decreases to zero. The density is positive for a nonzero triple at J>0. -/
theorem density_bound {q : Frame} {m : ℝ} (hu : q.U ∈ Ω) (hj : 0 ≤ q.J)
    (hm : |m| * bound q.U q.K q.Λ ≤ 1/2) (z : State) (Y : Fin 2 → State) :
    1/2 * base q z Y ≤ density q m z Y ∧ density q m z Y ≤ 3/2 * base q z Y := by
  have hy := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => ConeSpeed.metric_nonneg hu (Y i))
  obtain ⟨hl,hr⟩ := coercive hu hm z
  unfold base density
  rw [mul_left_comm (1/2 : ℝ) q.J, mul_left_comm (3/2 : ℝ) q.J]
  constructor <;> apply mul_le_mul_of_nonneg_left _ hj <;> linarith only [hl, hr, hy]

theorem density_pos {q : Frame} {m : ℝ} (hu : q.U ∈ Ω) (hj : 0 < q.J)
    (hm : |m| * bound q.U q.K q.Λ ≤ 1/2) (z : State) (Y : Fin 2 → State)
    (h : z ≠ 0 ∨ ∃ i, Y i ≠ 0) : 0 < density q m z Y := by
  apply lt_of_lt_of_le _ (density_bound hu hj.le hm z Y).1
  refine mul_pos (by norm_num) (mul_pos hj ?_)
  rcases h with h | ⟨i,hi⟩
  · exact add_pos_of_pos_of_nonneg (metric_pos hu z h)
      (Finset.sum_nonneg (fun j _ => ConeSpeed.metric_nonneg hu (Y j)))
  · exact add_pos_of_nonneg_of_pos (ConeSpeed.metric_nonneg hu z)
      (Finset.sum_pos' (fun j _ => ConeSpeed.metric_nonneg hu (Y j))
        ⟨i, Finset.mem_univ _, metric_pos hu _ hi⟩)


/-! ## Varying graph coefficients and commuted columns -/

structure Graph where
  q : Point → Frame
  cut : ℝ → ℝ
  ν : ℝ

namespace Graph

variable (g : Graph)

def fields : Fields where
  U x := (g.q x).U
  K x := (g.q x).K
  Λ x := (g.q x).Λ
  J x := (g.q x).J
  σ x := (g.q x).σ
  cut := g.cut
  ν := g.ν

def c (x : Point) := coeff (g.q x)
def d (i : Fin 2) (x : Point) := (g.q x).d i
def V (x : Point) := (g.q x).V
def C (i : Fin 2) (x : Point) := (g.q x).C i

def Z (v : Point → Col) (x : Point) := (g.c x).Z (v x)
def Y (v : Point → Col) (i : Fin 2) (x : Point) := (g.c x).Y (v x) i

def curve (v : Point → Col) (x : Point) (j : Dir) : Column.Curve (Fin 2) State :=
  ⟨fun t => g.c (line x j t), fun t => v (line x j t)⟩

def change (x : Point) (j : Dir) : Change :=
  ⟨partialD j g.fields.M x, fun i => partialD j (g.C i) x, partialD j g.V x⟩

def diff (v : Point → Col) (x : Point) (j : Dir) : Col :=
  ⟨partialD j (fun z => (v z).j) x, fun i => partialD j (fun z => (v z).k i) x,
    partialD j (fun z => (v z).v) x, fun i => partialD j (fun z => (v z).w i) x⟩

structure Smooth (v : Point → Col) (x : Point) : Prop where
  regular : Regular g.fields x
  d : ∀ i, DifferentiableAt ℝ (g.d i) x
  V : DifferentiableAt ℝ g.V x
  j : DifferentiableAt ℝ (fun z => (v z).j) x
  k : ∀ i, DifferentiableAt ℝ (fun z => (v z).k i) x
  dv : DifferentiableAt ℝ (fun z => (v z).v) x
  w : ∀ i, DifferentiableAt ℝ (fun z => (v z).w i) x

variable {g : Graph} {v : Point → Col} {x : Point}

namespace Smooth

theorem C (h : g.Smooth v x) (i : Fin 2) : DifferentiableAt ℝ (g.C i) x :=
  (((symbol_smooth i.succ h.regular.state).differentiableAt (by simp)).comp x
    h.regular.u).add ((h.d i).smul (differentiableAt_const (ContinuousLinearMap.id ℝ State)))

theorem Y (h : g.Smooth v x) (i : Fin 2) : DifferentiableAt ℝ (g.Y v i) x :=
  (h.w i).sub ((h.k i).smul h.V)

theorem Z (h : g.Smooth v x) : DifferentiableAt ℝ (g.Z v) x :=
  (h.regular.M.clm_apply h.dv).add (DifferentiableAt.sum
    (A := fun i z => g.C i z (g.Y v i z)) (u := Finset.univ)
    (fun i _ => (h.C i).clm_apply (h.Y i)))

theorem realizes (h : g.Smooth v x) (j : Dir) :
    (g.curve v x j).Realizes (g.c x) (v x) (diff v x j) (g.change x j) where
  coeff := by simp [curve]
  data := by simp [curve]
  dM := (along_line (E := Mat) (F := g.fields.M) h.regular.M j).hasDerivAt
  dC i := (along_line (E := Mat) (F := g.C i) (h.C i) j).hasDerivAt
  dV := (along_line h.V j).hasDerivAt
  dv := (along_line h.dv j).hasDerivAt
  dw i := (along_line (h.w i) j).hasDerivAt
  dk i := (along_line (h.k i) j).hasDerivAt

theorem Z_deriv (h : g.Smooth v x) (j : Dir) :
    partialD j (g.Z v) x = (g.c x).dZ (v x) (diff v x j) (g.change x j) :=
  (h.realizes j).derivZ.deriv

theorem Y_deriv (h : g.Smooth v x) (j : Dir) (i : Fin 2) :
    partialD j (g.Y v i) x = (g.c x).dY (v x) (diff v x j) (g.change x j) i :=
  ((h.realizes j).derivY i).deriv

variable {e : Errors}

theorem JL (g : Graph) (v : Point → Col) (x : Point) :
    g.fields.JL (g.Z v) x = (g.c x).JL (fun j => partialD j (g.Z v) x) := rfl

/-- Formula (actualZY) for the actual graph, including every derivative
of the coefficients M, Cᵢ and V. Here Q and Q₀ are the explicit column
sources. In particular the first source lies in the range of M. -/
theorem Z_eq (h : g.Smooth v x) (hr : Column.Raw (g.c x) (diff v x) e)
    (hR : (g.q x).M (g.q x).R = 0)
    (hRi : ∀ i, (g.q x).M ((g.q x).RK i) = (g.q x).C i (g.q x).R) :
    g.fields.JL (g.Z v) x =
      g.fields.M x ((g.c x).Q e (v x) (g.change x)) +
      g.fields.J x • (g.c x).Q₀ e (v x) (g.change x) := by
  rw [JL]
  simp only [h.Z_deriv]
  exact hr.state hR hRi (v x) (g.change x)

theorem Y_eq (h : g.Smooth v x) (hr : Column.Raw (g.c x) (diff v x) e)
    (hV : (g.q x).ℓ (g.q x).V = 0)
    (hw : ∀ i j, (g.q x).ℓ ((diff v x (.y i)).w j) = 0) (i : Fin 2) :
    (g.c x).D₀ (fun j => partialD j (g.Y v i) x) =
      -(g.c x).P (partialD (.y i) (g.Z v) x) + (g.c x).ehat e i +
      (g.c x).P ((g.c x).T (v x) (g.change x (.y i))) -
      (v x).k i • (g.c x).D₀ (fun j => partialD j g.V x) := by
  simp only [h.Y_deriv, h.Z_deriv]
  exact hr.transport hV i (hw i) (v x) (g.change x)


end Smooth

variable (g) (v) (x)

def S (j : Dir) (r : ℝ) := g.fields.A (line x j r)

def Zflux (j : Dir) (r : ℝ) := g.fields.quadratic (g.Z v) j (line x j r)
def Yflux := TransportFlux.flux (g.curve v x) (g.S x)
def flux (j : Dir) (r : ℝ) := g.Zflux v x j r + g.Yflux v x j r

def compression :=
  (g.q x).ΛU (g.q x).R + g.fields.J x *
    ((g.q x).ΛU (g.q x).V - ∑ i, partialD (.y i) (g.d i) x)

def squareY := TransportFlux.square (g.c x) (v x) (g.fields.A x)
def squareM := g.fields.A x (g.fields.M x (g.Z v x)) (g.fields.M x (g.Z v x))

/-- The source carrying no factor J contains the left factor M. -/
def sourceZ (e : Errors) :=
  2 * g.fields.A x (g.fields.test x (g.Z v x))
    (g.fields.M x ((g.c x).Q e (v x) (g.change x))) +
  2 * g.fields.J x * g.fields.A x (g.fields.test x (g.Z v x))
    ((g.c x).Q₀ e (v x) (g.change x))

def sourceY (e : Errors) :=
  TransportFlux.paired (g.c x) (v x) (g.fields.A x)
    (TransportFlux.source (g.c x) (v x) e (g.change x) (g.curve v x))

def errorY := TransportFlux.error (g.c x) (v x) (g.S x)

variable {g v x} {e : Errors}

namespace Smooth

theorem transport_frame (h : g.Smooth v x) :
    TransportFlux.Frame (g.c x) (g.curve v x) (g.fields.A x) (g.S x) where
  coeff j := (h.realizes j).coeff
  center j := by simp [S]
  symm := metric_comm _
  form j := along_line (E := LocalEnergy.Form State) (F := g.fields.A) h.regular.A j
  spacing j := along_line h.regular.spacing j
  speed := along_line h.regular.drift .a
  drift i := along_line (h.d i) (.y i)

theorem Zflux_diff (h : g.Smooth v x) (j : Dir) :
    DifferentiableAt ℝ (g.Zflux v x j) 0 := by
  have hz := along_line h.Z j
  have hf := along_line (E := LocalEnergy.Form State) (F := g.fields.flux j)
    (h.regular.flux j) j
  exact (hf.clm_apply hz).clm_apply hz

theorem Yflux_diff (h : g.Smooth v x) (j : Dir) :
    DifferentiableAt ℝ (g.Yflux v x j) 0 :=
  TransportFlux.flux_diff h.realizes h.transport_frame j

theorem flux_diff (h : g.Smooth v x) (j : Dir) :
    DifferentiableAt ℝ (g.flux v x j) 0 := (h.Zflux_diff j).add (h.Yflux_diff j)

theorem flux_time (h : g.Smooth v x) :
    g.flux v x .t 0 =
      density (g.q x) (g.fields.m x) (g.Z v x) (fun i => g.Y v i x) := by
  rw [flux, Yflux, TransportFlux.density h.realizes h.transport_frame, Zflux,
    line_zero, Fields.quadratic, Fields.flux_t, Fields.A, metric_comm _ (g.fields.test _ _) _,
    density, mul_add]
  rfl

theorem flux_divergence (h : g.Smooth v x) :
    ColumnFlux.divergence (g.flux v x) =
    g.fields.divergence (g.Z v) x + ColumnFlux.divergence (g.Yflux v x) := by
  have hf (j : Dir) : deriv (g.flux v x j) 0 =
      deriv (g.Zflux v x j) 0 + deriv (g.Yflux v x j) 0 :=
    ((h.Zflux_diff j).hasDerivAt.add (h.Yflux_diff j).hasDerivAt).deriv
  change ColumnFlux.divergence (g.flux v x) =
    ColumnFlux.divergence (g.Zflux v x) + ColumnFlux.divergence (g.Yflux v x)
  simp only [ColumnFlux.divergence, hf, Finset.sum_add_distrib]
  ring

theorem Z_balance (h : g.Smooth v x) (hr : Column.Raw (g.c x) (diff v x) e)
    (hR : (g.q x).M (g.q x).R = 0)
    (hRi : ∀ i, (g.q x).M ((g.q x).RK i) = (g.q x).C i (g.q x).R) :
    g.fields.divergence (g.Z v) x + g.fields.m' x * g.squareM v x =
      g.sourceZ v x e + g.fields.cross (g.Z v) x +
      g.fields.driftJ x * g.fields.A x (g.Z v x) (g.Z v x) +
      partialD .a g.fields.B x (g.Z v x) (g.Z v x) +
      g.fields.remainder x (g.Z v x) (g.Z v x) := by
  rw [squareM, h.regular.energy_with_square h.Z, h.Z_eq hr hR hRi, sourceZ,
    map_add, map_smul, smul_eq_mul]
  ring

theorem Y_balance (h : g.Smooth v x) (hr : Column.Raw (g.c x) (diff v x) e)
    (hV : (g.q x).ℓ (g.q x).V = 0)
    (hw : ∀ i j, (g.q x).ℓ ((diff v x (.y i)).w j) = 0) :
    ColumnFlux.divergence (g.Yflux v x) =
      TransportFlux.dy (g.curve v x) * g.squareY v x + g.errorY v x + g.sourceY v x e :=
  TransportFlux.raw hr hV hw h.realizes h.transport_frame


end Smooth

/-- At a point of the graph, the derivative of J entering the normal
production is not the compression coefficient multiplying the Y energy. -/
def spacingEquation (g : Graph) (x : Point) : Prop :=
  (g.c x).D₀ (fun j => partialD j g.fields.J x) + g.fields.J x * partialD .a g.fields.σ x =
    (g.q x).ΛU (g.q x).F

theorem normal_compression (hj : g.spacingEquation x) :
    g.fields.driftJ x = (g.q x).ΛU (g.q x).R +
      (∑ i, g.d i x * partialD (.y i) g.fields.J x) +
      g.fields.J x * ((g.q x).ΛU (g.q x).V - partialD .a g.fields.σ x) := by
  change g.fields.driftJ x - (∑ i, g.d i x * partialD (.y i) g.fields.J x) +
    g.fields.J x * partialD .a g.fields.σ x =
    (g.q x).ΛU ((g.q x).R + g.fields.J x • (g.q x).V) at hj
  rw [map_add, map_smul, smul_eq_mul] at hj
  linarith only [hj]

theorem Smooth.compression_eq (h : g.Smooth v x) (hj : g.spacingEquation x) :
    TransportFlux.dy (g.curve v x) = g.compression x :=
  h.transport_frame.compression (L := (g.q x).ΛU) hj

/-- The full local balance. Every summand is a function of the graph,
the actual column and its first derivatives, and the raw sources. -/
def balance (g : Graph) (v : Point → Col) (x : Point) (e : Errors) : Prop :=
  ColumnFlux.divergence (g.flux v x) + g.fields.m' x * g.squareM v x =
    g.sourceZ v x e + g.sourceY v x e + g.fields.cross (g.Z v) x +
    g.fields.driftJ x * g.fields.A x (g.Z v x) (g.Z v x) +
    g.compression x * g.squareY v x +
    partialD .a g.fields.B x (g.Z v x) (g.Z v x) +
    g.fields.remainder x (g.Z v x) (g.Z v x) + g.errorY v x

theorem Smooth.balance (h : g.Smooth v x) (hr : Column.Raw (g.c x) (diff v x) e)
    (hR : (g.q x).M (g.q x).R = 0)
    (hRi : ∀ i, (g.q x).M ((g.q x).RK i) = (g.q x).C i (g.q x).R)
    (hV : (g.q x).ℓ (g.q x).V = 0)
    (hw : ∀ i j, (g.q x).ℓ ((diff v x (.y i)).w j) = 0)
    (hj : g.spacingEquation x) : g.balance v x e := by
  rw [Graph.balance, h.flux_divergence, add_right_comm, h.Z_balance hr hR hRi,
    h.Y_balance hr hV hw, h.compression_eq hj]
  ring

end Graph

/-! ## Application to an ordinary Cartesian solution -/

namespace Solution
open Filter Topology
open PressureRows (Chart HasD db dy)
open Divergence (dt)

def graph (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) : Graph := ⟨q.frame, cut, ν⟩
def column (q : Chart) (x : Point) : Col := data (q.data x)

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν : ℝ}

private theorem part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {u : E} (j : Dir) (h : HasD x (vec j) f u) :
    partialD j f x = u := (partial_eq h.diff j).trans h.value

theorem regular (h : q.Valid x) (hc : DifferentiableAt ℝ cut (x (some 0))) (ν : ℝ) :
    Regular (graph q cut ν).fields x where
  state := h.ambient
  u := (h.U_D' db).diff
  k := (HasD.pi (h.K_D db)).diff
  speed := (h.speed_D db).diff
  spacing := (h.J_D db).diff
  drift := (h.σ_D db).diff
  cutoff := hc

theorem smooth (h : q.Valid x) (hc : DifferentiableAt ℝ cut (x (some 0))) (ν : ℝ)
    (hs : ContDiffAt ℝ 2 q.e.speed (q.args x)) :
    (graph q cut ν).Smooth (column q) x where
  regular := regular h hc ν
  d i := (HasD.mixed hs (PressureRows.axis i) (PressureRows.axis i)).diff.comp x
    (h.args_D db).diff
  V := (h.V_D db).diff
  j := (h.J_D db).diff
  k i := (h.K_D db i).diff
  dv := (h.V_D db).diff
  w i := (h.W_D db i).diff

theorem spacing (h : q.Valid x) (cut : ℝ → ℝ) (ν : ℝ) :
    (graph q cut ν).spacingEquation x := by
  change partialD .t q.J x + (q.frame x).σ * partialD .a q.J x -
    (q.frame x).dot (fun i => partialD (.y i) q.J x) +
    q.J x * partialD .a (fun z => (q.frame z).σ) x = (q.frame x).ΛU (q.frame x).F
  rw [part .t (h.J_D dt), part .a (h.J_D db), part .a (h.σ_D db)]
  have hd (i) : partialD (.y i) q.J x = (q.side x i).J := part (.y i) (h.J_D (dy i))
  simp only [hd]
  exact eq_sub_iff_add_eq.mp h.equations.geometry.1

theorem diff_eq (h : q.Valid x) (j : Dir) :
    Graph.diff (column q) x j = data (q.jet (vec j) x) := by
  change Column.Data.mk (partialD j q.J x) (fun i => partialD j (q.K i) x)
    (partialD j q.V x) (fun i => partialD j (q.W i) x) = _
  simp only [part j (h.J_D _), part j (h.V_D _), fun i => part j (h.K_D _ i),
    fun i => part j (h.W_D _ i)]
  rfl

theorem raw_column (h : q.Valid x) (cut : ℝ → ℝ) (ν : ℝ) :
    Column.Raw ((graph q cut ν).c x) (Graph.diff (column q) x) (source (q.frame x)) := by
  have hd : Graph.diff (column q) x = rows (q.jet dt x) (q.jet db x) (q.side x) := by
    funext j
    rw [diff_eq h]
    cases j <;> rfl
  rw [hd]
  exact raw h.equations

theorem gauge (h : q.Valid x) (i j : Fin 2) :
    q.e.ℓ ((Graph.diff (column q) x (.y i)).w j) = 0 := by
  rw [diff_eq h]
  exact ((h.W_D (dy i) j).linear q.e.ℓ).fixed (PressureRows.label (dy j)) (h.gauge (dy j))


/-- The only equation needed for a commuted column is the original
five-row system with its commutator sources. The branch cancellations
and the spacing equation come from the Cartesian solution. -/
theorem commuted_balance (h : q.Valid x) {v : Point → Col} {e : Errors}
    (hs : (graph q cut ν).Smooth v x)
    (hr : Column.Raw ((graph q cut ν).c x) (Graph.diff v x) e)
    (hw : ∀ i j, q.e.ℓ ((Graph.diff v x (.y i)).w j) = 0) :
    (graph q cut ν).balance v x e :=
  hs.balance hr h.base.eigen (fun i => (h.slope i).2) h.base.residual hw (spacing h cut ν)

/-- For the original rows the equation and the transverse gauge are
both consequences of the chart assumptions. -/
theorem balance (h : q.Valid x) (hc : DifferentiableAt ℝ cut (x (some 0))) (ν : ℝ)
    (hs : ContDiffAt ℝ 2 q.e.speed (q.args x)) :
    (graph q cut ν).balance (column q) x (source (q.frame x)) :=
  commuted_balance h (smooth h hc ν hs) (raw_column h cut ν) (gauge h)

/-- At a regular point, a nonzero state triple has strictly positive
time flux. The comparison constants do not use a positive lower bound on J. -/
theorem time_flux (h : q.Valid x) {v : Point → Col}
    (hs : (graph q cut ν).Smooth v x) (ha : ∀ j, axis (q.U x) j ≤ 2)
    (hk : ∀ i, |q.K i x| ≤ 1) {δ : ℝ}
    (hν : 0 ≤ ν) (hc : |cut (x (some 0))| ≤ 2*δ) (hδ : ν * δ ≤ 1/48) :
    let g := graph q cut ν
    let b := base (q.frame x) (g.Z v x) (fun i => g.Y v i x)
    1/2 * b ≤ g.flux v x .t 0 ∧ g.flux v x .t 0 ≤ 3/2 * b ∧
    ((g.Z v x ≠ 0 ∨ ∃ i, g.Y v i x ≠ 0) → 0 < g.flux v x .t 0) := by
  let g := graph q cut ν
  have hm := frame_small (q := q.frame x) h.ambient ha hk h.base.eigen h.base.normalized
    hν hc hδ
  have hd := density_bound (q := q.frame x) h.ambient h.positive.le hm
    (g.Z v x) (fun i => g.Y v i x)
  dsimp only
  rw [hs.flux_time]
  exact ⟨hd.1, hd.2, density_pos (q := q.frame x) h.ambient h.positive hm (g.Z v x)
    (fun i => g.Y v i x)⟩

theorem cross_cost (h : q.Valid x) {v : Point → Col}
    (hs : (graph q cut ν).Smooth v x) (ha : ∀ j, axis (q.U x) j ≤ 2)
    (hk : ∀ i, |q.K i x| ≤ 1) {δ : ℝ}
    (hν : 0 ≤ ν) (hc : |cut (x (some 0))| ≤ 2*δ) (hδ : ν * δ ≤ 1/48) :
    let g := graph q cut ν
    |g.fields.cross (g.Z v) x| ≤ 2 * q.J x * size (q.U x) (g.Z v x) *
      ∑ i, size (q.U x) (partialD (.y i) (g.Z v) x) :=
  hs.regular.transverse_cost h.positive.le ha
    (frame_small (q := q.frame x) h.ambient ha hk h.base.eigen h.base.normalized hν hc hδ)
    ((graph q cut ν).Z v)


/-- Differentiating the polarized kernel along the actual graph gives
the missing cancellation in the order-one coefficient of the energy. -/
theorem kernel_cancel (h : q.Valid x) (hc : DifferentiableAt ℝ cut (x (some 0))) (ν : ℝ) :
    partialD .a (graph q cut ν).fields.B x (q.frame x).R (q.frame x).R = 0 := by
  let g := graph q cut ν
  let R := fun z => (q.frame z).R
  have hb := (along_line (E := LocalEnergy.Form State) (F := g.fields.B)
    (regular h hc ν).B .a).hasDerivAt
  have hr := (along_line (F := R) (h.R_D db).diff .a).hasDerivAt
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), g.fields.B (line x .a t) (R (line x .a t)) = 0 := by
    have hl : ContinuousAt (line x .a) (0:ℝ) := by unfold line; fun_prop
    have ht : Filter.Tendsto (line x .a) (𝓝 (0:ℝ)) (𝓝 x) := by
      simpa only [line_zero] using hl.tendsto
    filter_upwards [ht.eventually h.germ] with t ht
    have h₀ : g.fields.M (line x .a t) (R (line x .a t)) = 0 := ht.eigen
    rw [Fields.B, ContinuousLinearMap.comp_apply, h₀, map_zero]
  have hs : ∀ u w, g.fields.B (line x .a 0) u w = g.fields.B (line x .a 0) w u := by
    rw [line_zero]
    intro u w
    exact (normal_adj h.ambient u w).trans (metric_comm _ _ _)
  have hp := LowTest.kernel_pair (V := State)
    (A := fun t => g.fields.B (line x .a t)) (R := fun t => R (line x .a t)) hb hr hs he
  simp only [line_zero] at hp
  exact hp

end Solution

end MHDFourCusp.MHD.PressureEnergy
end

