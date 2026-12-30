import MHDFourCusp.Pressure

/-!
# The ordinary differentiated MHD equations in pressure coordinates

All vectors here belong to the eight-dimensional primitive state space.
The two transverse matrices are the physical MHD matrices. A frame
records the values and the partial derivatives of the normalized
eigenpair at the current state and slope. A variation records ordinary
derivatives of the five entries of the graph data.

The input equations are the physical equation and its three ordinary
spatial derivatives, before projection by the pressure row. No equation
for a principal row or for the longitudinal quotient is an input.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows

abbrev Axis := Fin 2
abbrev Slopes := Axis → ℝ
abbrev Bundle := Axis → State
abbrev Mat := State →L[ℝ] State

/-- The same five slots describe a point of the graph and each of its
ordinary variations. For example, b.W i is the b derivative of W i. -/
structure Data where
  U : State
  J : ℝ
  K : Slopes
  V : State
  W : Bundle

/-- First derivatives of a chosen branch are evaluated with the other
argument held fixed. The row is constant in the chart. -/
structure Frame extends Data where
  ℓ : Row
  Λ : ℝ
  R : State
  d : Slopes
  RK : Bundle
  ΛU : Row
  RU : Mat

def tilted (K : Slopes) (u : State) : Mat :=
  longitudinal u - ∑ i, K i • transverse i u

namespace Frame

variable (q : Frame)

def A : Mat := tilted q.K q.U
def AU := fderiv ℝ (tilted q.K) q.U
def D (i : Axis) : Mat := transverse i q.U
def DU (i : Axis) := fderiv ℝ (transverse i) q.U
def M : Mat := q.A - q.Λ • ContinuousLinearMap.id ℝ State
def C (i : Axis) : Mat := q.D i + q.d i • ContinuousLinearMap.id ℝ State
def MU (u : State) : Mat := q.AU u - q.ΛU u • ContinuousLinearMap.id ℝ State

def dot (k : Slopes) : ℝ := ∑ i, q.d i * k i
def turn (k : Slopes) : State := ∑ i, k i • q.RK i
def skew (k : Slopes) (v : State) : State := ∑ i, k i • q.C i v
def drift (k : Slopes) (v : State) : State := ∑ i, k i • q.D i v
def div (w : Bundle) : State := ∑ i, q.D i (w i)
def change (u : State) : State := ∑ i, q.DU i u (q.W i)

def F : State := q.R + q.J • q.V
def G : State := q.M q.V + q.div q.W
def σ : ℝ := -q.ℓ q.G
def quot : State := q.J⁻¹ • q.F

/-- Ordinary product rules, with no division in F', G' or σ'. -/
def Λ' (h : Data) : ℝ := q.ΛU h.U + q.dot h.K
def R' (h : Data) : State := q.RU h.U + q.turn h.K
def A' (h : Data) : Mat := q.AU h.U - ∑ i, h.K i • q.D i
def M' (h : Data) : Mat := q.MU h.U - ∑ i, h.K i • q.C i
def F' (h : Data) : State := q.R' h + h.J • q.V + q.J • h.V
def G' (h : Data) : State := q.M' h q.V + q.M h.V + q.change h.U + q.div h.W
def σ' (h : Data) : ℝ := -q.ℓ (q.G' h)
def quot' (h : Data) : State := q.J⁻¹ • (q.F' h - h.J • q.quot)

/-- Separate the derivatives of K,V,W from the undifferentiated
state coefficients. Only the state direction enters the latter. -/
def principal (h : Data) : ℝ :=
  (∑ i, q.ℓ (q.C i q.V) * h.K i) - q.ℓ (q.M h.V + q.div h.W)

def low (u : State) : State := q.MU u q.V + q.change u
def remainder (u : State) : ℝ := -q.ℓ (q.low u)

theorem M_apply (v : State) : q.M v = q.A v - q.Λ • v := rfl
theorem C_apply (i : Axis) (v : State) : q.C i v = q.D i v + q.d i • v := rfl
theorem MU_apply (u v : State) : q.MU u v = q.AU u v - q.ΛU u • v := rfl

theorem skew_eq (k : Slopes) (v : State) :
    q.skew k v = q.drift k v + q.dot k • v := by
  simp only [skew,drift,dot,C_apply,smul_add,smul_smul,Finset.sum_add_distrib,
    Finset.sum_smul,mul_comm (k _)]

theorem A'_eq (h : Data) (v : State) : q.A' h v = q.AU h.U v - q.drift h.K v := by
  simp only [A',drift,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]

theorem M'_eq (h : Data) (v : State) : q.M' h v = q.MU h.U v - q.skew h.K v := by
  simp only [M',skew,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]

theorem M'_apply (h : Data) (v : State) :
    q.M' h v = q.A' h v - q.Λ' h • v := by
  rw [M'_eq,MU_apply,skew_eq,A'_eq,Λ',add_smul]
  abel

theorem G'_eq (h : Data) : q.G' h =
    q.M h.V + q.div h.W - q.skew h.K q.V + q.low h.U := by
  rw [G',M'_eq,low]
  abel

theorem split (h : Data) : q.σ' h = q.principal h + q.remainder h.U := by
  rw [σ',G'_eq,principal,remainder,skew,map_add,map_sub,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm (h.K _)]
  ring

theorem quot_eq (hJ : q.J ≠ 0) : q.J • q.quot = q.F := smul_inv_smul₀ hJ _

theorem quot'_eq (hJ : q.J ≠ 0) (h : Data) :
    q.J • q.quot' h = q.F' h - h.J • q.quot := smul_inv_smul₀ hJ _

theorem F'_eq (hJ : q.J ≠ 0) (h : Data) :
    q.F' h = q.J • q.quot' h + h.J • q.quot := by rw [quot'_eq _ hJ,sub_add_cancel]

/-- Direct substitution of the ordinary Cartesian derivatives. -/
theorem graph_equation (φ : ℝ) (u : State) :
    u - φ • q.quot + longitudinal q.U q.quot +
      ∑ i, transverse i q.U (q.W i - q.K i • q.quot) =
    u + q.A q.quot - φ • q.quot + q.div q.W := by
  simp only [A,tilted,div,D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,map_sub,map_smul,Finset.sum_sub_distrib]
  abel

end Frame

variable {q : Frame} {φ : ℝ} {u : State} {h : Data} {p : ℝ} {v : State}

/-- The first-order pressure gauge and the physical equation. Here φ is
the speed of the graph at fixed label and u is its state derivative. -/
structure Physical (q : Frame) (φ : ℝ) (u : State) : Prop where
  positive : 0 < q.J
  eigen : q.M q.R = 0
  normalized : q.ℓ q.R = 1
  residual : q.ℓ q.V = 0
  gauge : q.ℓ u = 0
  equation : u + q.A q.quot - φ • q.quot + q.div q.W = 0

/-- A single ordinary spatial derivative. The arguments p,v are the
derivatives of φ,u. The physical equation still contains the quotient. -/
structure Differential (q : Frame) (φ : ℝ) (h : Data) (p : ℝ) (v : State) : Prop where
  eigen : q.M' h q.R + q.M (q.R' h) = 0
  normalized : q.ℓ (q.R' h) = 0
  residual : q.ℓ h.V = 0
  gauge : q.ℓ v = 0
  equation : v + q.A' h q.quot + q.A (q.quot' h) - p • q.quot - φ • q.quot' h +
    q.change h.U + q.div h.W = 0

namespace Physical

theorem unit (f : Physical q φ u) : q.ℓ q.F = 1 := by
  simp only [Frame.F,map_add,map_smul,f.normalized,f.residual,smul_zero,add_zero]

theorem kernel (f : Physical q φ u) : q.M q.quot = q.M q.V := by
  rw [Frame.quot,Frame.F,map_smul,map_add,map_smul,f.eigen,zero_add,inv_smul_smul₀ f.positive.ne']

/-- Project the actual equation onto the fixed pressure row, then
substitute the speed back into all eight equations. -/
theorem values (f : Physical q φ u) :
    φ = q.Λ - q.J*q.σ ∧ u = -q.σ • q.F - q.G := by
  have hm := f.kernel
  rw [Frame.M_apply] at hm
  have he := f.equation
  rw [sub_eq_iff_eq_add.mp hm] at he
  have hv : u + (q.Λ - φ) • q.quot + q.G = 0 := by
    rw [Frame.G,sub_smul]
    exact (by abel : _ = u + (q.M q.V + q.Λ • q.quot) - φ • q.quot + q.div q.W).trans he
  have h₁ := congrArg q.ℓ hv
  rw [map_add,map_add,f.gauge,zero_add,Frame.quot,map_smul,map_smul,f.unit,
    smul_eq_mul,smul_eq_mul,mul_one,map_zero] at h₁
  have hσ : q.Λ - φ = q.J*q.σ := by
    have hh : (q.Λ - φ) * q.J⁻¹ = q.σ := eq_neg_of_add_eq_zero_left h₁
    rw [← hh,mul_left_comm,mul_inv_cancel₀ f.positive.ne',mul_one]
  rw [hσ,mul_comm,mul_smul,q.quot_eq f.positive.ne'] at hv
  refine ⟨by linarith only [hσ],?_⟩
  rw [neg_smul]
  apply sub_eq_zero.mp
  rw [show u - (-(q.σ • q.F) - q.G) = u + q.σ • q.F + q.G by abel,hv]

theorem derivative_kernel (f : Physical q φ u) (g : Differential q φ h p v) :
    q.M' h q.quot + q.M (q.quot' h) = q.M' h q.V + q.M h.V := by
  apply (smul_right_inj f.positive.ne').mp
  rw [smul_add,← map_smul,← map_smul,q.quot_eq f.positive.ne',q.quot'_eq f.positive.ne',
    Frame.F,Frame.F']
  simp only [map_add,map_sub,map_smul,f.kernel,eq_neg_of_add_eq_zero_left g.eigen,smul_add]
  abel

/-- Differentiate the two scalar and state equations by applying the
fixed gauge to a derivative of the physical system. This also explains
the cancellation of the derivatives of the quotient in these rows. -/
theorem differentiated (f : Physical q φ u) (g : Differential q φ h p v) :
    p = q.Λ' h - h.J*q.σ - q.J*q.σ' h ∧
    v = -q.σ' h • q.F - q.σ • q.F' h - q.G' h := by
  have hv : v + (q.Λ' h - p - h.J*q.σ) • q.quot + q.σ • q.F' h + q.G' h = 0 := by
    have he := g.equation
    rw [f.values.1] at he
    rw [Frame.G', ← f.derivative_kernel g,Frame.M'_apply,q.M_apply (q.quot' h),
      q.F'_eq f.positive.ne' h]
    calc
      _ = v + q.A' h q.quot + q.A (q.quot' h) - p • q.quot -
        (q.Λ - q.J*q.σ) • q.quot' h + q.change h.U + q.div h.W := by module
      _ = 0 := he
  have hf : q.ℓ (q.F' h) = 0 := by
    simp only [Frame.F',map_add,map_smul,g.normalized,f.residual,g.residual,smul_zero,add_zero]
  have h₁ := congrArg q.ℓ hv
  rw [map_add,map_add,map_add,g.gauge,zero_add,Frame.quot,map_smul,map_smul,f.unit,
    smul_eq_mul,smul_eq_mul,mul_one,map_smul,hf,smul_zero,add_zero,map_zero] at h₁
  have hσ : q.Λ' h - p - h.J*q.σ = q.J*q.σ' h := by
    have hh : (q.Λ' h - p - h.J*q.σ) * q.J⁻¹ = q.σ' h := eq_neg_of_add_eq_zero_left h₁
    rw [← hh,mul_left_comm,mul_inv_cancel₀ f.positive.ne',mul_one]
  rw [hσ,mul_comm q.J,mul_smul,q.quot_eq f.positive.ne'] at hv
  refine ⟨by linarith only [hσ],?_⟩
  rw [neg_smul]
  apply sub_eq_zero.mp
  rw [show v - (-(q.σ' h • q.F) - q.σ • q.F' h - q.G' h) =
     v + q.σ' h • q.F + q.σ • q.F' h + q.G' h by abel,hv]

end Physical

/-- The data s,b,y are the ordinary derivatives in time, label and the
two transverse directions. The last four equalities express equality
of mixed second derivatives of the chart and its state. -/
structure Equations (q : Frame) (φ : ℝ) (s b : Data) (y : Axis → Data) : Prop where
  physical : Physical q φ s.U
  label : Differential q φ b s.J (q.F' s)
  side : ∀ i, Differential q φ (y i) (s.K i) (s.W i)
  Ub : b.U = q.F
  Uy : ∀ i, (y i).U = q.W i
  Kb : ∀ i, b.K i = (y i).J
  Ky : ∀ i j, (y i).K j = (y j).K i
  Wb : ∀ i, b.W i = q.F' (y i)
  Wy : ∀ i j, (y i).W j = (y j).W i

variable {s b : Data} {y : Axis → Data}

/-- Physical operator on a column with ordinary derivatives zs,zb,zy. -/
def Frame.operator (q : Frame) (zs zb : State) (zy : Bundle) : State :=
  zs + q.σ • zb + q.J⁻¹ • q.M zb + q.div zy

namespace Equations

/-- The two forms of the operator coincide. -/
theorem operator_eq (e : Equations q φ s b y) (zs zb : State) (zy : Bundle) :
    q.operator zs zb zy =
      zs - φ • (q.J⁻¹ • zb) + longitudinal q.U (q.J⁻¹ • zb) +
        ∑ i, transverse i q.U (zy i - q.K i • (q.J⁻¹ • zb)) := by
  simp only [Frame.operator,Frame.M_apply,Frame.A,tilted,Frame.div,Frame.D,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,map_sub,map_smul,Finset.sum_sub_distrib,
    e.physical.values.1,sub_smul,smul_sub,Finset.smul_sum,smul_comm (q.K _)]
  rw [mul_comm q.J,mul_smul,smul_inv_smul₀ e.physical.positive.ne']
  module

/-- The b derivative of the physical equation gives actualquot directly.
In particular, differentiating the tilted symbol also gives a slope
derivative, which cancels against the one in the transverse divergence. -/
theorem quotient (e : Equations q φ s b y) :
    q.J^2 • q.operator (q.quot' s) (q.quot' b) (fun i => q.quot' (y i)) =
      -q.AU q.F q.F - q.J • q.change q.F := by
  have hJ := e.physical.positive.ne'
  have hd : q.div b.W = q.J • q.div (fun i => q.quot' (y i)) + q.drift b.K q.quot := by
    simp only [Frame.div,Frame.drift,e.Wb,q.F'_eq hJ,map_add,map_smul,e.Kb,
      Finset.sum_add_distrib,Finset.smul_sum]
  have he := e.label.equation
  rw [q.F'_eq hJ,Frame.A'_eq,e.Ub,e.physical.values.1,hd] at he
  have hi : q.J • q.operator (q.quot' s) (q.quot' b) (fun i => q.quot' (y i))
      + q.AU q.F q.quot + q.change q.F = 0 := by
    rw [Frame.operator,smul_add,smul_add,smul_inv_smul₀ hJ,q.M_apply]
    calc
      _ = q.J • q.quot' s + s.J • q.quot + (q.AU q.F q.quot - q.drift b.K q.quot) +
        q.A (q.quot' b) - s.J • q.quot - (q.Λ - q.J*q.σ) • q.quot' b + q.change q.F +
        (q.J • q.div (fun i => q.quot' (y i)) + q.drift b.K q.quot) := by module
      _ = 0 := he
  have hh := congrArg (q.J • ·) hi
  dsimp only at hh
  rw [smul_add,smul_add,← map_smul,q.quot_eq hJ,smul_zero] at hh
  rw [sq,mul_smul]
  apply sub_eq_zero.mp
  rwa [show ∀ a b c : State, a - (-b - c) = a + b + c by intros; abel]

/-- Last row of fix:principal, with its exact source. -/
theorem compatibility (e : Equations q φ s b y) (i : Axis) :
    b.W i - q.J • (y i).V - q.turn (y i).K - (y i).J • q.V = q.RU (q.W i) := by
  rw [e.Wb,Frame.F',Frame.R',e.Uy]
  abel

theorem geometry (e : Equations q φ s b y) :
    s.J + q.σ*b.J - q.dot (fun i => (y i).J) = q.ΛU q.F - q.J*q.σ' b ∧
    ∀ i, s.K i + q.σ*b.K i - q.dot (fun j => (y j).K i) =
      q.ΛU (q.W i) - q.J*q.σ' (y i) := by
  constructor
  · rw [(e.physical.differentiated e.label).1,Frame.Λ',e.Ub,funext e.Kb]
    ring
  · intro i
    rw [(e.physical.differentiated (e.side i)).1,Frame.Λ',e.Uy,e.Kb,funext (e.Ky i)]
    ring

end Equations

namespace Frame

variable (q : Frame)

def cross (y : Axis → Data) : State := ∑ i, q.C i (q.turn (y i).K)

def QV : State :=
  q.RU q.G - q.turn (fun i => q.ΛU (q.W i)) - q.ΛU q.F • q.V -
    q.low q.F - q.div (fun i => q.RU (q.W i))

def sourceJ : ℝ := q.ΛU q.F - q.J * q.remainder q.F
def sourceK (i : Axis) : ℝ := q.ΛU (q.W i) - q.J * q.remainder (q.W i)
def sourceV : State :=
  q.QV - q.remainder q.F • q.R + q.J • q.turn (fun i => q.remainder (q.W i))
def sourceW (i : Axis) : State := -q.low (q.W i) - q.remainder (q.W i) • q.F

theorem cross_eq (y : Axis → Data) :
    q.cross y = q.div (fun i => q.turn (y i).K) +
      ∑ i, q.d i • q.turn (y i).K := by
  simp only [cross,C_apply,div,Finset.sum_add_distrib]

theorem turn_add (k k' : Slopes) :
    q.turn (fun i => k i + k' i) = q.turn k + q.turn k' := by
  simp only [turn,add_smul,Finset.sum_add_distrib]

theorem turn_sub (k k' : Slopes) :
    q.turn (fun i => k i - k' i) = q.turn k - q.turn k' := by
  simp only [turn,sub_smul,Finset.sum_sub_distrib]

theorem turn_mul (c : ℝ) (k : Slopes) :
    q.turn (fun i => c * k i) = c • q.turn k := by
  simp only [turn,mul_smul,Finset.smul_sum]

theorem turn_div (y : Axis → Data) :
    q.turn (fun j => q.dot (fun i => (y i).K j)) = ∑ i, q.d i • q.turn (y i).K := by
  simp only [turn,dot,Finset.smul_sum,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]

end Frame

namespace Equations

theorem differentiated_G (e : Equations q φ s b y) :
    q.G' b = q.M b.V + q.J • q.div (fun i => (y i).V) +
      q.div (fun i => q.turn (y i).K) - q.dot b.K • q.V +
      q.low q.F + q.div (fun i => q.RU (q.W i)) := by
  have hd : q.div b.W = q.div (fun i => q.RU (q.W i)) +
      q.div (fun i => q.turn (y i).K) + q.drift b.K q.V +
      q.J • q.div (fun i => (y i).V) := by
    simp only [Frame.div,Frame.drift,e.Wb,Frame.F',Frame.R',e.Uy,map_add,map_smul,
      e.Kb,Finset.sum_add_distrib,Finset.smul_sum]
  rw [q.G'_eq,e.Ub,hd,q.skew_eq]
  abel

theorem slope_transport (e : Equations q φ s b y) :
    q.turn s.K + q.σ • q.turn b.K =
      q.turn (fun i => q.ΛU (q.W i)) - q.J • q.turn (fun i => q.σ' (y i)) +
      ∑ i, q.d i • q.turn (y i).K := by
  have hk : (fun i => s.K i + q.σ * b.K i) = fun i =>
      (q.ΛU (q.W i) - q.J*q.σ' (y i)) + q.dot (fun j => (y j).K i) :=
    funext fun i => sub_eq_iff_eq_add.mp (e.geometry.2 i)
  rw [← q.turn_mul,← q.turn_add,hk,q.turn_add,q.turn_sub,q.turn_mul,q.turn_div]

/-- Transport F using its decomposition R + JV. -/
theorem transport_F (e : Equations q φ s b y) :
    q.F' s + q.σ • q.F' b = -q.RU q.G + q.turn (fun i => q.ΛU (q.W i)) +
      (∑ i, q.d i • q.turn (y i).K) - q.J • q.turn (fun i => q.σ' (y i)) +
      (q.ΛU q.F + q.dot b.K - q.J*q.σ' b) • q.V + q.J • (s.V + q.σ • b.V) := by
  have hk := e.slope_transport
  rw [Frame.F',Frame.F',Frame.R',Frame.R',e.Ub,e.physical.values.2,
    map_sub,map_smul,(e.physical.differentiated e.label).1,Frame.Λ',e.Ub,
    eq_sub_iff_add_eq.mpr hk]
  module

/-- Compare transport of F from the physical equation and its
decomposition. The term dot(b.K) V occurs with opposite signs. -/
theorem transport_V (e : Equations q φ s b y) :
    q.J • (s.V + q.σ • b.V) + q.M b.V + q.J • q.div (fun i => (y i).V) +
      q.cross y + q.σ' b • q.R - q.J • q.turn (fun i => q.σ' (y i)) = q.QV := by
  have he := (e.physical.differentiated e.label).2
  have ht := e.transport_F
  rw [he,e.differentiated_G,neg_smul,show q.σ' b • q.F =
    q.σ' b • (q.R + q.J • q.V) from rfl] at ht
  rw [Frame.QV,q.cross_eq]
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr ht.symm)
  module

theorem split_side (e : Equations q φ s b y) :
    q.turn (fun i => q.σ' (y i)) =
      q.turn (fun i => q.principal (y i)) + q.turn (fun i => q.remainder (q.W i)) := by
  simp only [q.split,e.Uy,q.turn_add]

end Equations

/-- All rows in fix:principal. The sources in fix:actualsources involve
only the frame, hence no derivatives of the unknown graph data. -/
structure Principal (q : Frame) (s b : Data) (y : Axis → Data) : Prop where
  J : s.J + q.σ*b.J - q.dot (fun i => (y i).J) + q.J * q.principal b = q.sourceJ
  K : ∀ i, s.K i + q.σ*b.K i - q.dot (fun j => (y j).K i) +
    q.J * q.principal (y i) = q.sourceK i
  V : q.J • (s.V + q.σ • b.V) + q.M b.V + q.J • q.div (fun i => (y i).V) +
    q.cross y + q.principal b • q.R - q.J • q.turn (fun i => q.principal (y i)) = q.sourceV
  W : ∀ i, s.W i + q.σ • b.W i + q.div (fun j => (y j).W i) + q.M (y i).V +
    q.principal (y i) • q.F - q.skew (fun j => (y j).K i) q.V = q.sourceW i
  compatibility : ∀ i, b.W i - q.J • (y i).V - q.turn (y i).K - (y i).J • q.V =
    q.RU (q.W i)

theorem Equations.principal (e : Equations q φ s b y) : Principal q s b y := by
  refine ⟨?_,?_,?_,?_,e.compatibility⟩
  · rw [e.geometry.1,q.split,e.Ub,Frame.sourceJ]
    ring
  · intro i
    rw [e.geometry.2 i,q.split,e.Uy,Frame.sourceK]
    ring
  · rw [Frame.sourceV,← e.transport_V,e.split_side,q.split,e.Ub,add_smul]
    simp only [smul_add]
    abel
  · intro i
    rw [(e.physical.differentiated (e.side i)).2,Frame.G'_eq,q.split,e.Uy,
      funext (e.Wy i),funext (e.Ky i),e.Wb,Frame.sourceW,neg_smul,add_smul]
    abel

end MHDFourCusp.MHD.PressureRows
