import MHDFourCusp.PressureRows
import MHDFourCusp.Divergence
import BranchResidual
import BranchLinear
import ImplicitBranch
import BranchRegion
import Normal

/-!
# From an ordinary MHD solution to all five pressure rows

Work in one local lift of the periodic cylinder. Start with a Cartesian
solution u, a graph Φ, a constant pressure row ℓ and a differentiable
normalized eigenpair of the tilted pencil. The only coordinate condition
is that ℓ evaluated on the pulled-back state equals the longitudinal
label plus a constant.

The residual V is defined by division where J is positive. We differentiate
the Cartesian equation, the normalization and the eigenvector identity
in the graph variables. The resulting jets satisfy PressureRows.Equations.
No derivative of the physical equation is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows
open Filter Topology
open Divergence (Point Field Scalar dt dx SolvesAt)
open scoped ContDiff

section Derivative

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The directional evaluation of the ordinary Fréchet derivative. -/
def D (a : E) (f : E → F) (z : E) : F := fderiv ℝ f z a

/-- Keep differentiability with each partial derivative for product rules. -/
structure HasD (z a : E) (f : E → F) (u : F) : Prop where
  diff : DifferentiableAt ℝ f z
  value : D a f z = u

namespace HasD

variable {z a : E} {f g : E → F} {u v : F}

theorem eval (h : DifferentiableAt ℝ f z) (a : E) : HasD z a f (D a f z) := ⟨h,rfl⟩

theorem const (z a : E) (u : F) : HasD z a (fun _ => u) 0 :=
  ⟨differentiableAt_const _,by simp [D]⟩

theorem change (h : HasD z a f u) (he : u = v) : HasD z a f v := he ▸ h

theorem congr (h : HasD z a f u) (he : f =ᶠ[𝓝 z] g) : HasD z a g u :=
  ⟨he.differentiableAt_iff.mp h.diff,by rw [← h.value,D,D,he.fderiv_eq]⟩

theorem unique (h : HasD z a f u) (h' : HasD z a f v) : u = v := h.value.symm.trans h'.value

theorem fixed (h : HasD z a f u) (w : F) (he : ∀ᶠ x in 𝓝 z, f x = w) : u = 0 :=
  (h.congr (g := fun _ => w) he).unique (const z a w)

theorem add (h : HasD z a f u) (h' : HasD z a g v) :
    HasD z a (fun x => f x + g x) (u + v) := by
  refine ⟨h.diff.add h'.diff,?_⟩
  rw [← h.value,← h'.value,D,D,D,fderiv_add h.diff h'.diff]
  rfl

theorem sub (h : HasD z a f u) (h' : HasD z a g v) :
    HasD z a (fun x => f x - g x) (u - v) := by
  refine ⟨h.diff.sub h'.diff,?_⟩
  rw [← h.value,← h'.value,D,D,D,fderiv_sub h.diff h'.diff]
  rfl

theorem smul {r : E → ℝ} {b : ℝ} (h : HasD z a r b) (h' : HasD z a f u) :
    HasD z a (fun x => r x • f x) (b • f z + r z • u) := by
  refine ⟨h.diff.smul h'.diff,?_⟩
  rw [← h.value,← h'.value,D,D,D,fderiv_smul h.diff h'.diff,add_comm]
  rfl

theorem apply {A : E → F →L[ℝ] G} {B : F →L[ℝ] G}
    (h : HasD z a A B) (h' : HasD z a f u) :
    HasD z a (fun x => A x (f x)) (B (f z) + A z u) := by
  refine ⟨h.diff.clm_apply h'.diff,?_⟩
  rw [← h.value,← h'.value,D,D,D,fderiv_clm_apply h.diff h'.diff,add_comm]
  rfl

theorem comp {k : F → G} {w : G} (hk : HasD (f z) u k w) (hf : HasD z a f u) :
    HasD z a (fun x => k (f x)) w := by
  refine ⟨hk.diff.comp z hf.diff,?_⟩
  change fderiv ℝ (k ∘ f) z a = _
  rw [fderiv_comp z hk.diff hf.diff,ContinuousLinearMap.comp_apply,← hk.value,← hf.value]
  rfl

theorem linear (h : HasD z a f u) (L : F →L[ℝ] G) :
    HasD z a (fun x => L (f x)) (L u) :=
  (show HasD (f z) u L (L u) from ⟨L.differentiableAt,by rw [D,L.fderiv]⟩).comp h

theorem prod {k : E → G} {w : G} (h : HasD z a f u) (h' : HasD z a k w) :
    HasD z a (fun x => (f x,k x)) (u,w) := by
  have hd := h.diff.hasFDerivAt.prodMk h'.diff.hasFDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  rw [← h.value,← h'.value,D,hd.fderiv]
  rfl

theorem sum {f : Axis → E → F} {u : Axis → F} (h : ∀ i, HasD z a (f i) (u i)) :
    HasD z a (fun x => ∑ i, f i x) (∑ i, u i) := by
  refine ⟨DifferentiableAt.sum (fun i _ => (h i).diff),?_⟩
  rw [D,fderiv_sum (fun i _ => (h i).diff),ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (h i).value

theorem pi {f : Axis → E → ℝ} {u : Slopes} (h : ∀ i, HasD z a (f i) (u i)) :
    HasD z a (fun x i => f i x) u := by
  refine ⟨differentiableAt_pi.mpr fun i => (h i).diff,?_⟩
  rw [D,fderiv_pi (fun i => (h i).diff)]
  exact funext fun i => (h i).value

theorem mixed (h : ContDiffAt ℝ 2 f z) (a b : E) :
    HasD z a (D b f) (D a (D b f) z) :=
  eval (((h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
    (differentiableAt_const b)) a

theorem commute (h : ContDiffAt ℝ 2 f z) (a b : E) :
    D a (D b f) z = D b (D a f) z := by
  have hd := ((h.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  have he (a b : E) : D a (D b f) z = fderiv ℝ (fderiv ℝ f) z a b := by
    simpa [D] using DFunLike.congr_fun (hd.clm_apply (hasFDerivAt_const b z)).fderiv a
  rw [he, he, h.isSymmSndFDerivAt (by simp) a b]

end HasD
end Derivative

abbrev Args := State × Slopes

def axis (i : Axis) : Args := (0,Pi.single i 1)

def pencil : Args → Mat := Cusp.Branch.pencil longitudinal transverse

theorem pencil_D {w : Args} (hu : w.1 ∈ Ω) (a : Args) :
    HasD w a pencil (D a.1 (tilted w.2) w.1 - ∑ i, a.2 i • transverse i w.1) := by
  have hl : DifferentiableAt ℝ longitudinal w.1 :=
    (symbol_smooth _ hu).differentiableAt (by simp)
  have hd (i) : DifferentiableAt ℝ (transverse i) w.1 :=
    (symbol_smooth _ hu).differentiableAt (by simp)
  have ht : HasD w.1 a.1 (tilted w.2)
      (D a.1 longitudinal w.1 - ∑ i, w.2 i • D a.1 (transverse i) w.1) := by
    have hc i := (HasD.const w.1 a.1 (w.2 i)).smul (HasD.eval (hd i) a.1)
    exact (HasD.eval hl _).sub (HasD.sum fun i => (hc i).change (by rw [zero_smul ℝ (transverse i w.1),zero_add]))
  have hf : HasD w a Prod.fst a.1 := by
    exact ⟨differentiableAt_fst,by rw [D,fderiv_fst]; rfl⟩
  have hk i : HasD w a (fun x => x.2 i) (a.2 i) :=
    (show HasD w a Prod.snd a.2 from ⟨differentiableAt_snd,by rw [D,fderiv_snd]; rfl⟩).linear
      (ContinuousLinearMap.proj i)
  have hp := ((HasD.eval hl a.1).comp hf).sub (HasD.sum fun i =>
    (hk i).smul ((HasD.eval (hd i) a.1).comp hf))
  apply hp.change
  rw [ht.value,Finset.sum_add_distrib]
  abel

/-- A choice of speed and normalized eigenvector, with a constant row. -/
structure Eigen where
  ℓ : Row
  speed : Args → ℝ
  vector : Args → State

namespace Eigen

variable (e : Eigen)

def M (w : Args) := pencil w - e.speed w • ContinuousLinearMap.id ℝ State

def frame (q : Data) : Frame :=
  let w := (q.U,q.K)
  { toData := q
    ℓ := e.ℓ
    Λ := e.speed w
    R := e.vector w
    d := fun i => D (axis i) e.speed w
    RK := fun i => D (axis i) e.vector w
    ΛU := (fderiv ℝ e.speed w).comp (ContinuousLinearMap.inl ℝ State Slopes)
    RU := (fderiv ℝ e.vector w).comp (ContinuousLinearMap.inl ℝ State Slopes) }

structure Regular (e : Eigen) (w : Args) : Prop where
  speed : DifferentiableAt ℝ e.speed w
  vector : DifferentiableAt ℝ e.vector w
  eigen : ∀ᶠ v in 𝓝 w, e.M v (e.vector v) = 0
  unit : ∀ᶠ v in 𝓝 w, e.ℓ (e.vector v) = 1

theorem components (a : Args) : a = (a.1,0) + ∑ i, a.2 i • axis i := by
  apply Prod.ext
  · simp [Prod.fst_sum,axis]
  · apply funext
    rw [Fin.forall_fin_two]
    simp [Prod.snd_sum,axis,Finset.sum_apply,Pi.single_apply]

theorem state_plus_slope {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Args → F) (w a : Args) :
    D a f w = D (a.1,0) f w + ∑ i, a.2 i • D (axis i) f w := by
  unfold D
  exact (congrArg (fderiv ℝ f w) (components a)).trans (by rw [map_add,map_sum]; simp)

namespace Regular
variable {e} {q : Data}

theorem speed_D (he : e.Regular (q.U,q.K)) (h : Data) :
    HasD (q.U,q.K) (h.U,h.K) e.speed ((e.frame q).Λ' h) := by
  refine ⟨he.speed,?_⟩
  rw [state_plus_slope,Frame.Λ',Frame.dot]
  simp only [smul_eq_mul,mul_comm (h.K _)]
  rfl

theorem vector_D (he : e.Regular (q.U,q.K)) (h : Data) :
    HasD (q.U,q.K) (h.U,h.K) e.vector ((e.frame q).R' h) :=
  ⟨he.vector,state_plus_slope ..⟩

theorem matrix_D (he : e.Regular (q.U,q.K)) (hu : q.U ∈ Ω) (h : Data) :
    HasD (q.U,q.K) (h.U,h.K) e.M ((e.frame q).M' h) := by
  have hp : HasD (q.U,q.K) (h.U,h.K) pencil ((e.frame q).A' h) := pencil_D hu _
  have hm := hp.sub ((he.speed_D h).smul (HasD.const _ _ (ContinuousLinearMap.id ℝ State)))
  apply hm.change
  rw [smul_zero,add_zero]
  apply ContinuousLinearMap.ext
  intro v
  exact ((e.frame q).M'_apply h v).symm

theorem eigen_D (he : e.Regular (q.U,q.K)) (hu : q.U ∈ Ω) (h : Data) :
    (e.frame q).M' h (e.frame q).R + (e.frame q).M ((e.frame q).R' h) = 0 :=
  ((he.matrix_D hu h).apply (he.vector_D h)).fixed 0 he.eigen

theorem unit_D (he : e.Regular (q.U,q.K)) (h : Data) :
    e.ℓ ((e.frame q).R' h) = 0 :=
  ((he.vector_D h).linear e.ℓ).fixed 1 he.unit

end Regular
end Eigen

def db : Point := dx 0
def dy (i : Axis) : Point := dx i.succ
def label : Point →L[ℝ] ℝ := Cusp.Cartesian.longitudinal 2

@[simp] theorem label_b : label db = 1 := by
  change Cusp.Cartesian.e (some (0 : Fin 3)) (some 0) = 1
  simp [Cusp.Cartesian.e]

@[simp] theorem label_t : label dt = 0 := by
  change Cusp.Cartesian.e (n := 2) none (some 0) = 0
  simp [Cusp.Cartesian.e]

@[simp] theorem label_y (i : Axis) : label (dy i) = 0 := by
  change Cusp.Cartesian.e (n := 2) (some i.succ) (some 0) = 0
  simp [Cusp.Cartesian.e,Pi.single_apply]

/-- A Cartesian field, a graph and a choice of normalized branch. -/
structure Chart where
  u : Field
  Φ : Scalar
  e : Eigen

namespace Chart

variable (g : Chart)

def graph (z : Point) := z + (g.Φ z - label z) • db
def U (z : Point) := g.u (g.graph z)
def J := D db g.Φ
def K (i : Axis) := D (dy i) g.Φ
def W (i : Axis) := D (dy i) g.U
def args (z : Point) : Args := (g.U z,fun i => g.K i z)
def V (z : Point) := (g.J z)⁻¹ • (D db g.U z - g.e.vector (g.args z))
def data (z : Point) : Data :=
  ⟨g.U z,g.J z,fun i => g.K i z,g.V z,fun i => g.W i z⟩
def frame (z : Point) : Frame := g.e.frame (g.data z)
def jet (a z : Point) : Data :=
  ⟨D a g.U z,D a g.J z,fun i => D a (g.K i) z,D a g.V z,fun i => D a (g.W i) z⟩
def side (z : Point) (i : Axis) := g.jet (dy i) z

/-- The hypotheses concern the Cartesian solution, the coordinate map,
and an ordinary differentiable eigenpair. For a signed pressure chart
set e.ℓ to Pressure.row d. -/
structure Valid (g : Chart) (z : Point) : Prop where
  solution : ContDiffAt ℝ 2 g.u (g.graph z)
  physical : ∀ᶠ p in 𝓝 (g.graph z), SolvesAt g.u p
  graph : ContDiffAt ℝ 2 g.Φ z
  positive : 0 < g.J z
  coordinate : ∃ c : ℝ, ∀ᶠ x in 𝓝 z, g.e.ℓ (g.U x) = label x + c
  eigen : g.e.Regular (g.args z)

variable {g} {z : Point}

theorem graph_D (h : DifferentiableAt ℝ g.Φ z) (a : Point) :
    HasD z a g.graph (a + (D a g.Φ z - label a) • db) := by
  have hi : HasD z a id a := ⟨differentiableAt_id,by simp [D]⟩
  have he := hi.add (((HasD.eval h a).sub (hi.linear label)).smul (HasD.const _ _ db))
  exact he.change (by rw [smul_zero,add_zero])

theorem U_D (h : DifferentiableAt ℝ g.Φ z) (hu : DifferentiableAt ℝ g.u (g.graph z))
    (a : Point) :
    D a g.U z = D a g.u (g.graph z) +
      (D a g.Φ z - label a) • D db g.u (g.graph z) := by
  change D a (fun x => g.u (g.graph x)) z = _
  rw [((HasD.eval hu _).comp (graph_D h a)).value]
  simp only [D,map_add,map_smul]

theorem F_eq (h : g.J z ≠ 0) : (g.frame z).F = D db g.U z := by
  change g.e.vector (g.args z) + g.J z • ((g.J z)⁻¹ •
    (D db g.U z - g.e.vector (g.args z))) = _
  rw [smul_inv_smul₀ h,add_sub_cancel]

theorem physical_quot (h : DifferentiableAt ℝ g.Φ z)
    (hu : DifferentiableAt ℝ g.u (g.graph z)) (hp : g.J z ≠ 0) :
    (g.frame z).quot = D db g.u (g.graph z) := by
  rw [Frame.quot,F_eq hp,U_D h hu,label_b,sub_smul,one_smul,add_sub_cancel]
  exact inv_smul_smul₀ hp _

theorem physical_eq (h : DifferentiableAt ℝ g.Φ z)
    (hu : DifferentiableAt ℝ g.u (g.graph z)) (hp : g.J z ≠ 0)
    (hs : SolvesAt g.u (g.graph z)) :
    D dt g.U z + (g.frame z).A (g.frame z).quot - D dt g.Φ z • (g.frame z).quot +
      (g.frame z).div (g.frame z).W = 0 := by
  rw [← Frame.graph_equation,physical_quot h hu hp,U_D h hu,label_t,sub_zero,add_sub_cancel_right]
  have hw (i) : (g.frame z).W i - (g.frame z).K i • D db g.u (g.graph z) =
      D (dy i) g.u (g.graph z) := by
    change D (dy i) g.U z - D (dy i) g.Φ z • _ = _
    rw [U_D h hu,label_y,sub_zero,add_sub_cancel_right]
  simp only [hw]
  have he := hs.2
  rw [residual,Fin.sum_univ_succ,← add_assoc] at he
  exact he

namespace Valid

variable (h : g.Valid z)
include h

theorem graph_smooth : ContDiffAt ℝ 2 g.graph z :=
  contDiffAt_id.add ((h.graph.sub label.contDiff.contDiffAt).smul contDiffAt_const)

theorem state_smooth : ContDiffAt ℝ 2 g.U z := h.solution.comp z h.graph_smooth

theorem ambient : g.U z ∈ Ω := h.physical.self_of_nhds.1

theorem U_D' (a : Point) : HasD z a g.U (g.jet a z).U :=
  HasD.eval (h.state_smooth.differentiableAt (by decide)) _

theorem J_D (a : Point) : HasD z a g.J (g.jet a z).J := HasD.mixed h.graph a db

theorem K_D (a : Point) (i : Axis) : HasD z a (g.K i) ((g.jet a z).K i) :=
  HasD.mixed h.graph a (dy i)

theorem W_D (a : Point) (i : Axis) : HasD z a (g.W i) ((g.jet a z).W i) :=
  HasD.mixed h.state_smooth a (dy i)

theorem args_D (a : Point) :
    HasD z a g.args ((g.jet a z).U,(g.jet a z).K) :=
  (h.U_D' a).prod (HasD.pi (h.K_D a))

theorem R_D (a : Point) :
    HasD z a (fun x => (g.frame x).R) ((g.frame z).R' (g.jet a z)) :=
  (Eigen.Regular.vector_D (q := g.data z) h.eigen (g.jet a z)).comp (f := g.args) (h.args_D a)

theorem speed_D (a : Point) :
    HasD z a (fun x => (g.frame x).Λ) ((g.frame z).Λ' (g.jet a z)) :=
  (Eigen.Regular.speed_D (q := g.data z) h.eigen (g.jet a z)).comp (f := g.args) (h.args_D a)

theorem V_D (a : Point) : HasD z a g.V (g.jet a z).V :=
  HasD.eval (((h.J_D a).diff.inv h.positive.ne').smul
    ((HasD.mixed h.state_smooth a db).diff.sub (h.R_D a).diff)) a

theorem J_positive : ∀ᶠ x in 𝓝 z, 0 < g.J x :=
  (h.J_D db).diff.continuousAt.eventually (lt_mem_nhds h.positive)

theorem gauge (a : Point) :
    ∀ᶠ x in 𝓝 z, g.e.ℓ (D a g.U x) = label a := by
  obtain ⟨c,hc⟩ := h.coordinate
  have he : (fun x => g.e.ℓ (g.U x)) =ᶠ[𝓝 z] (fun x => label x + c) := hc
  filter_upwards [h.state_smooth.eventually (by simp),he.fderiv (𝕜 := ℝ)] with x hx hdx
  have hd := ((HasD.eval (hx.differentiableAt (by decide)) a).linear g.e.ℓ).value
  rw [← hd,D,hdx,fderiv_add_const,label.fderiv]

theorem germ : ∀ᶠ x in 𝓝 z, Physical (g.frame x) (D dt g.Φ x) (D dt g.U x) := by
  have ht := h.graph_smooth.continuousAt.tendsto
  have ha := (h.args_D db).diff.continuousAt.tendsto
  filter_upwards [h.J_positive,h.gauge db,h.gauge dt,h.graph.eventually (by simp),
    ht.eventually (h.solution.eventually (by simp)),ht.eventually h.physical,
    ha.eventually h.eigen.eigen,ha.eventually h.eigen.unit] with x hj hb hs hΦ hu hp hm hn
  refine ⟨hj,hm,hn,?_,hs.trans label_t,physical_eq (hΦ.differentiableAt (by decide))
    (hu.differentiableAt (by decide)) hj.ne' hp⟩
  change g.e.ℓ ((g.J x)⁻¹ • (D db g.U x - g.e.vector (g.args x))) = 0
  rw [map_smul,map_sub,hb,label_b,hn,sub_self,smul_zero]

theorem base : Physical (g.frame z) (D dt g.Φ z) (g.jet dt z).U := h.germ.self_of_nhds

theorem F_D (a : Point) :
    HasD z a (D db g.U) ((g.frame z).F' (g.jet a z)) := by
  have hf := (h.R_D a).add ((h.J_D a).smul (h.V_D a))
  apply (hf.congr ?_).change
  · rw [Frame.F',add_assoc]
    rfl
  · exact h.J_positive.mono fun _ hx => F_eq hx.ne'

theorem A_D (a : Point) :
    HasD z a (fun x => (g.frame x).A) ((g.frame z).A' (g.jet a z)) :=
  (pencil_D (w := g.args z) h.ambient _).comp (f := g.args) (h.args_D a)

theorem M_D (a : Point) :
    HasD z a (fun x => (g.frame x).M) ((g.frame z).M' (g.jet a z)) :=
  (Eigen.Regular.matrix_D (q := g.data z) h.eigen h.ambient _).comp (f := g.args) (h.args_D a)

theorem div_D (a : Point) :
    HasD z a (fun x => (g.frame x).div (g.frame x).W)
      ((g.frame z).change (g.jet a z).U + (g.frame z).div (g.jet a z).W) := by
  have hd i : HasD z a (fun x => (g.frame x).D i) ((g.frame z).DU i (g.jet a z).U) :=
    (HasD.eval ((symbol_smooth _ h.ambient).differentiableAt (by simp)) _).comp (h.U_D' a)
  apply (HasD.sum fun i => (hd i).apply (h.W_D a i)).change
  rw [Finset.sum_add_distrib]
  rfl

theorem G_D (a : Point) :
    HasD z a (fun x => (g.frame x).G) ((g.frame z).G' (g.jet a z)) := by
  apply (((h.M_D a).apply (h.V_D a)).add (h.div_D a)).change
  rw [Frame.G',add_assoc _ ((g.frame z).change _)]
  rfl

theorem σ_D (a : Point) :
    HasD z a (fun x => (g.frame x).σ) ((g.frame z).σ' (g.jet a z)) :=
  (h.G_D a).linear (-g.e.ℓ)

/-- Differentiate J times the quotient. This retains an identity with
no derivative of an inverse and uses division only at the base point. -/
theorem quotient_D (a : Point) :
    HasD z a (fun x => (g.frame x).quot) ((g.frame z).quot' (g.jet a z)) := by
  have hf : HasD z a (fun x => (g.frame x).F) ((g.frame z).F' (g.jet a z)) :=
    (h.F_D a).congr (h.J_positive.mono fun _ hx => (F_eq hx.ne').symm)
  have hq : DifferentiableAt ℝ (fun x => (g.frame x).quot) z :=
    ((h.J_D a).diff.inv h.positive.ne').smul hf.diff
  have he := (h.J_D a).smul (HasD.eval hq a)
  have hc : (fun x => g.J x • (g.frame x).quot) =ᶠ[𝓝 z] (fun x => (g.frame x).F) :=
    h.J_positive.mono fun x hx => (g.frame x).quot_eq hx.ne'
  have ht := (he.congr hc).unique hf
  refine ⟨hq,?_⟩
  apply (smul_right_inj h.base.positive.ne').mp
  rw [Frame.quot'_eq _ h.base.positive.ne']
  exact eq_sub_iff_add_eq'.mpr ht

/-- The derivative of the original, unprojected physical equation,
including derivatives of the actual MHD matrices. -/
theorem differential (a : Point) :
    Differential (g.frame z) (D dt g.Φ z) (g.jet a z)
      (D a (D dt g.Φ) z) (D a (D dt g.U) z) := by
  have ht := HasD.mixed h.state_smooth a dt
  have hΦ := HasD.mixed h.graph a dt
  refine ⟨Eigen.Regular.eigen_D (q := g.data z) h.eigen h.ambient _,
    Eigen.Regular.unit_D (q := g.data z) h.eigen _,?_,?_,?_⟩
  · exact ((h.V_D a).linear g.e.ℓ).fixed 0 (h.germ.mono fun _ hx => hx.residual)
  · exact (ht.linear g.e.ℓ).fixed 0 (h.germ.mono fun _ hx => hx.gauge)
  · have he := ((ht.add ((h.A_D a).apply (h.quotient_D a))).sub
      (hΦ.smul (h.quotient_D a))).add (h.div_D a)
    have hz := he.fixed 0 (h.germ.mono fun _ hx => hx.equation)
    rw [← hz]
    abel

/-- The mixed derivatives here are those of the original graph and
the pulled-back state. -/
theorem equations :
    Equations (g.frame z) (D dt g.Φ z) (g.jet dt z) (g.jet db z) (g.side z) := by
  refine ⟨h.base,?_,?_,(F_eq h.positive.ne').symm,fun _ => rfl,?_,?_,?_,?_⟩
  · have hb := h.differential db
    rw [HasD.commute h.graph db dt,HasD.commute h.state_smooth db dt,(h.F_D dt).value] at hb
    exact hb
  · intro i
    have hy := h.differential (dy i)
    rw [HasD.commute h.graph (dy i) dt,HasD.commute h.state_smooth (dy i) dt] at hy
    exact hy
  · exact fun i => HasD.commute h.graph db (dy i)
  · exact fun i j => HasD.commute h.graph (dy i) (dy j)
  · exact fun i => (HasD.commute h.state_smooth db (dy i)).trans (h.F_D (dy i)).value
  · exact fun i j => HasD.commute h.state_smooth (dy i) (dy j)

theorem principal :
    Principal (g.frame z) (g.jet dt z) (g.jet db z) (g.side z) := h.equations.principal

/-- The differentiated slope identities of fix:slope hold in the
actual chart for both transverse directions. -/
theorem slope (i : Axis) :
    (g.frame z).ℓ ((g.frame z).RK i) = 0 ∧
    (g.frame z).M ((g.frame z).RK i) = (g.frame z).C i (g.frame z).R := by
  let k : Data := ⟨0,0,Pi.single i 1,0,0⟩
  have hm := Eigen.Regular.eigen_D (q := g.data z) h.eigen h.ambient k
  have hn := Eigen.Regular.unit_D (q := g.data z) h.eigen k
  change (g.frame z).M' k (g.frame z).R + (g.frame z).M ((g.frame z).R' k) = 0 at hm
  change (g.frame z).ℓ ((g.frame z).R' k) = 0 at hn
  have hr : (g.frame z).R' k = (g.frame z).RK i := by
    simp [Frame.R',Frame.turn,k,Pi.single_apply,ite_smul]
  have hh (v : State) : (g.frame z).M' k v = -(g.frame z).C i v := by
    rw [Frame.M'_eq,Frame.MU_apply]
    simp [Frame.skew,k,Pi.single_apply,ite_smul]
  rw [hr] at hn
  rw [hr,hh] at hm
  exact ⟨hn,(neg_add_eq_zero.mp hm).symm⟩

end Valid

/-- The physical operator written in the pressure chart. -/
def L (g : Chart) (v : Field) (z : Point) : State :=
  (g.frame z).operator (D dt v z) (D db v z) (fun i => D (dy i) v z)

namespace Valid
variable (h : g.Valid z)
include h

theorem quotient :
    (g.frame z).J^2 • g.L (fun x => (g.frame x).quot) z =
      -(g.frame z).AU (g.frame z).F (g.frame z).F -
      (g.frame z).J • (g.frame z).change (g.frame z).F := by
  simp only [L, (h.quotient_D _).value]
  exact h.equations.quotient

theorem physical_derivative :
    (fun x => (g.frame x).quot) =ᶠ[𝓝 z] (fun x => D db g.u (g.graph x)) := by
  filter_upwards [h.graph.eventually (by simp), h.J_positive,
    h.graph_smooth.continuousAt.tendsto.eventually (h.solution.eventually (by simp))]
    with x hΦ hp hu
  exact physical_quot (hΦ.differentiableAt (by decide)) (hu.differentiableAt (by decide)) hp.ne'

/-- Actualquot written for the pullback of the Cartesian x derivative. -/
theorem quotient_x :
    g.J z ^ 2 • g.L (fun x => D db g.u (g.graph x)) z =
      -(fderiv ℝ (tilted (g.args z).2) (g.U z)) (D db g.U z) (D db g.U z) -
      g.J z • ∑ i, fderiv ℝ (transverse i) (g.U z) (D db g.U z) (g.W i z) := by
  have he := h.quotient
  rw [F_eq h.positive.ne'] at he
  simp only [L,D,h.physical_derivative.fderiv_eq (𝕜 := ℝ)] at he
  exact he

end Valid
end Chart

namespace Eigen
open Pressure

/-- A smooth simple branch exists near every oblique point with zero
slope. The pressure normalization here uses any nonzero signed scale.
There is no assumption on a reference simple wave. -/
structure Magnetosonic (e : Eigen) (i : Family) (u : State) (d : ℝ) : Prop where
  signed : e.ℓ = row d
  smooth : ∀ᶠ w in 𝓝 (u,(0 : Slopes)),
    ContDiffAt ℝ ∞ e.speed w ∧ ContDiffAt ℝ ∞ e.vector w ∧ e.Regular w ∧
    LinearMap.ker (e.M w).toLinearMap = Submodule.span ℝ ({e.vector w} : Set State)
  flat : ∀ᶠ v in 𝓝 u,
    e.speed (v,0) = eigenvalue i v ∧ e.vector (v,0) = normalized i v (row d)

set_option maxHeartbeats 1200000 in
theorem magnetosonic (i : Family) {u : State} (hu : u ∈ oblique) {d : ℝ} (hd : d ≠ 0) :
    ∃ e : Eigen, e.Magnetosonic i u d := by
  let w : Args := (u,0)
  let r (v : State) := normalized i v (row d)
  let z := (r u,eigenvalue i u)
  let F := Cusp.Branch.residual pencil (row d)
  have eig {v : State} (hv : v ∈ oblique) :
      longitudinal v (r v) = eigenvalue i v • r v := by
    rw [show r v = (row d (column i v))⁻¹ • column i v from rfl,map_smul,
      column_eigen i hv,smul_comm]
  have hn {v : State} (hv : v ∈ oblique) : row d (r v) = 1 := unit (row_ne i hv.1 hd)
  have hzero {v : State} (hv : v ∈ oblique) :
      F ((v,0),r v,eigenvalue i v) = 0 := by
    simp only [F,Cusp.Branch.residual,pencil,Cusp.Branch.pencil_plane,eig hv,hn hv,sub_self]
    rfl
  have dom : ∀ᶠ v in 𝓝 w, v.1 ∈ Ω :=
    (continuous_fst.tendsto w).eventually (domain_open.mem_nhds hu.1)
  have smooth : ∀ᶠ x in 𝓝 (w,z), ContDiffAt ℝ ∞ F x := by
    filter_upwards [(continuous_fst.tendsto (w,z)).eventually dom] with x hx
    exact Cusp.Branch.residual_smooth pencil (row d) x (symmetric.pencil_smooth x.1 hx)
  have simple (v : State) (hv : longitudinal u v = eigenvalue i u • v) :
      ∃ a : ℝ, v = a • r u := by
    obtain ⟨a,ha⟩ := eigen_simple i hu v hv
    refine ⟨a * row d (column i u),?_⟩
    rw [ha,mul_smul,show r u = (row d (column i u))⁻¹ • column i u from rfl,
      smul_inv_smul₀ (row_ne i hu.1 hd)]
  have inj (v : State × ℝ) (hv : fderiv ℝ F (w,z) (0,v) = 0) : v = 0 := by
    rw [show F = Cusp.Branch.residual pencil (row d) from rfl,
      Cusp.Branch.residual_deriv pencil (row d) (w,z) (symmetric.pencil_smooth w hu.1) v] at hv
    change (pencil (u,0) v.1 - eigenvalue i u • v.1 - v.2 • r u,row d v.1) = 0 at hv
    rw [pencil,Cusp.Branch.pencil_plane] at hv
    exact Cusp.Branch.constrained_injective (metric u) (longitudinal u) _ _ (row d)
      (metric_pos hu.1) (symbol_adj 0 hu.1) (eig hu) simple (hn hu) v hv
  obtain ⟨f,_,hf,unique⟩ := Cusp.Branch.local_branch F w z (hzero hu) smooth inj
  let e : Eigen := ⟨row d,fun p => (f p).2,fun p => (f p).1⟩
  refine ⟨e,rfl,?_,?_⟩
  · filter_upwards [dom,eventually_eventually_nhds.mpr hf] with p hp hn'
    obtain ⟨reg,eq,one⟩ := hn'.self_of_nhds
    refine ⟨reg.snd,reg.fst,⟨reg.snd.differentiableAt (by simp),
      reg.fst.differentiableAt (by simp),?_,?_⟩,
      Cusp.Branch.residual_kernel pencil (row d) (p,f p)
        (symmetric.pencil_smooth p hp) eq one⟩
    · exact hn'.mono fun _ h => congrArg Prod.fst h.2.1
    · exact hn'.mono fun _ h => sub_eq_zero.mp (congrArg Prod.snd h.2.1)
  · have hc : ContinuousAt (fun v : State => ((v,(0 : Slopes)),r v,eigenvalue i v)) u :=
      (continuousAt_id.prodMk_nhds continuousAt_const).prodMk_nhds
        ((normalized_smooth hu (row_ne i hu.1 hd)).continuousAt.prodMk_nhds
          (eigenvalue_smooth i hu).continuousAt)
    filter_upwards [oblique_open.mem_nhds hu,hc.tendsto.eventually unique] with v hv he
    have hh := he (hzero hv)
    exact ⟨congrArg Prod.snd hh.symm,congrArg Prod.fst hh.symm⟩

end Eigen

/-! ## Recovery of the label derivatives -/


namespace Frame

def coeff (q : Frame) : Cusp.Column.Coeff Axis State :=
  ⟨q.J,q.σ,q.d,q.M,q.D,q.R,q.RK,q.V,q.ℓ⟩

def model (q : Frame) : Cusp.Normal.Model Axis State :=
  ⟨q.W,q.RU,q.ΛU,q.AU - q.ΛU.smulRight (ContinuousLinearMap.id ℝ State),q.DU⟩

theorem QV_eq (q : Frame) : q.QV = Cusp.Normal.sourceV q.coeff q.model := by
  change q.RU q.G - q.turn (fun i => q.ΛU (q.W i)) - q.ΛU q.F • q.V -
      (q.MU q.F q.V + q.change q.F) - q.div (fun i => q.RU (q.W i)) =
    q.RU q.G - q.turn (fun i => q.ΛU (q.W i)) - q.ΛU q.F • q.V -
      q.MU q.F q.V - q.change q.F - q.div (fun i => q.RU (q.W i))
  abel

end Frame

open Cusp.Normal

def Data.state (h : Data) : Cusp.Normal.State Axis MHD.State := (h.V,h.W)
def Data.geometry (h : Data) : Geometry Axis := (h.J,h.K)

theorem HasD.line {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z a : E} {f : E → F} {u : F}
    (h : HasD z a f u) :
    HasDerivAt (fun r : ℝ => f (z + r • a)) u 0 := by
  have hl : HasDerivAt (fun r : ℝ => z + r • a) a 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add z
  have he : HasFDerivAt f (fderiv ℝ f z) (z + (0:ℝ) • a) := by simpa using h.diff.hasFDerivAt
  rw [← h.value]
  exact he.comp_hasDerivAt (0:ℝ) hl

namespace Chart

variable (g : Chart)

def normalJet (z : Point) : Jet Axis MHD.State :=
  ⟨(g.jet dt z).state,(g.jet db z).state,fun i => (g.side z i).state,
    fun i => (g.side z i).geometry,(g.frame z).σ' (g.jet db z),
    fun i => (g.frame z).σ' (g.side z i)⟩

def trace (z : Point) (i : Axis) : Curve Axis MHD.State :=
  ⟨fun t => (g.frame (z + t • dy i)).M,fun j t => (g.frame (z + t • dy i)).D j,
    fun t => g.V (z + t • dy i),fun j t => g.W j (z + t • dy i)⟩

namespace Valid
variable {g} {z : Point} (h : g.Valid z)
include h

theorem normal_raw : Raw (g.frame z).coeff (g.frame z).model (g.normalJet z) := by
  refine ⟨fun i => (h.slope i).1,?_,h.equations.label.residual,?_,?_⟩
  · exact ((h.V_D dt).linear g.e.ℓ).fixed 0 (h.germ.mono fun _ hx => hx.residual)
  · exact h.equations.transport_V.trans (g.frame z).QV_eq
  · intro i
    have hc := h.equations.compatibility i
    rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add,sub_eq_iff_eq_add] at hc
    change (g.jet db z).W i = (g.frame z).J • (g.side z i).V + (g.frame z).turn (g.side z i).K +
      (g.side z i).J • (g.frame z).V + (g.frame z).RU ((g.frame z).W i)
    rw [hc]
    abel

theorem normal_trace (i : Axis) :
    Trace (g.trace z i) (g.frame z).coeff (g.frame z).model (g.normalJet z) i := by
  refine ⟨?_,?_,?_,?_,(h.M_D (dy i)).line,?_,(h.V_D (dy i)).line,
    fun j => (h.W_D (dy i) j).line,(h.σ_D (dy i)).line.deriv⟩
  · simp only [trace,zero_smul,add_zero]; rfl
  · intro j
    simp only [trace,zero_smul,add_zero]; rfl
  · simp only [trace,zero_smul,add_zero]; rfl
  · intro j
    simp only [trace,zero_smul,add_zero]; rfl
  · intro j
    exact ((HasD.eval ((symbol_smooth j.succ h.ambient).differentiableAt (by simp)) _).comp
      (f := g.U) (h.U_D' (dy i))).line

/-- Solving for the label derivatives introduces no inverse of J.
Only tangential derivatives of (V,W) carry the prefactor J. -/
theorem recover (gap : Gap (g.frame z).coeff) :
    (g.jet db z).state =
      g.J z • (timeMap gap (g.jet dt z).state +
        ∑ i, transverseMap gap i (g.side z i).state) +
      (∑ i, slopeMap gap i (g.side z i).geometry) +
      source (g.frame z).coeff (g.frame z).model gap.solve :=
  normal_directions gap h.normal_raw (g.trace z) h.normal_trace

theorem recover_bound (gap : Gap (g.frame z).coeff) :
    ‖(g.normalJet z).a‖ ≤
      |(g.frame z).coeff.J| * (‖timeMap gap‖ * ‖(g.normalJet z).t‖ +
        ∑ i, ‖transverseMap gap i‖ * ‖(g.normalJet z).y i‖) +
      (∑ i, ‖slopeMap gap i‖ * ‖(g.normalJet z).g i‖) +
      ‖source (g.frame z).coeff (g.frame z).model gap.solve‖ :=
  normal_bound gap h.normal_raw (g.trace z) h.normal_trace

end Valid
end Chart

/-- One gap for all states and slopes in a neighborhood of a flat
oblique state. The only smallness condition on the other variables is
the size of Jσ. No positive lower bound on J is needed. -/
theorem Eigen.Magnetosonic.gap {e : Eigen} {i : Family} {u : MHD.State} {d : ℝ}
    (h : e.Magnetosonic i u d) (hu : u ∈ oblique) :
    ∃ δ > (0:ℝ), ∀ᶠ w in 𝓝 (u,(0 : Slopes)), ∀ q : Data, (q.U,q.K) = w →
      |q.J * (e.frame q).σ| ≤ δ/2 → ∃ gap : Gap (e.frame q).coeff, gap.δ = δ := by
  let p : Args := (u,0)
  have dom : ∀ᶠ w in 𝓝 p, w.1 ∈ Ω :=
    (continuous_fst.tendsto p).eventually (domain_open.mem_nhds hu.1)
  obtain ⟨r,hr,good⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.smooth.and dom)
  let K := Metric.closedBall p r
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall p r)
  have hn (w : K) : Cusp.Inverse.Normal e.ℓ.toLinearMap (e.vector w) (e.M w).toLinearMap
      (Cusp.Branch.bilinear (metric w.val.1)) := by
    obtain ⟨⟨_,_,reg,ker⟩,hw⟩ := good w.property
    exact ⟨reg.unit.self_of_nhds,metric_comm _,metric_pos hw,
      symmetric.shifted_adjoint w hw _,ker⟩
  have hR : Continuous (fun w : K => e.vector w) :=
    continuous_iff_continuousAt.mpr fun w =>
      (good w.property).1.2.1.continuousAt.comp (continuous_subtype_val.continuousAt)
  have hM : Continuous (fun w : K => e.M w) := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    have hs := (good w.property).1.1.continuousAt
    have ha := (symmetric.pencil_smooth w (good w.property).2).continuousAt
    exact (ha.sub (hs.smul continuousAt_const)).comp (continuous_subtype_val.continuousAt)
  obtain ⟨δ,hδ,lower⟩ := Cusp.Inverse.uniform_lower e.ℓ.toLinearMap
    (fun w : K => e.vector w) (fun w => (e.M w).toLinearMap)
    (fun w => Cusp.Branch.bilinear (metric w.val.1)) hn hR
    ((hM.comp continuous_fst).clm_apply continuous_snd)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds p hr] with w hw
  rintro q rfl hs
  exact ⟨⟨(hn ⟨_,hw⟩).normalized,δ,hδ,lower ⟨_,hw⟩,hs⟩,rfl⟩

end MHDFourCusp.MHD.PressureRows
