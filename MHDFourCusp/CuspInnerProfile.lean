import MHDFourCusp.CuspScalingLimits
import MHDFourCusp.PressureTraceResult

/-!
# The incoming profile at every first contact

Put r = √(T-t). At a zero x of the terminal spacing, move the pressure
label by r s, keeping the two periodic variables fixed. Measure physical
displacements from the central ray at time t.
First find the limit of the second label derivative. Integrate twice
in s to recover the normalized spacing and once more to recover the
position. A separate integration gives the state. The last step
uses the strictly increasing limiting cubic to pass to the fixed
physical variable y. Both the state and the longitudinal derivative
then converge uniformly on every bounded y interval.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Cusp Set Filter Topology
open PressureRows (Chart db)
open PressureEnergy (Box event)
open Top (Cell level)
open Sobolev (path)
open Cusp.FullBoundary (Problem Development Greatest)
open scoped ContDiff

variable {b : Box} {q : Chart} {c Y R : ℝ} {x : Cell b}
  {X : Cell b → ℝ} {f v d e g₃ : Cell b → Q}
  {P : Problem 2 State} {D₀ : Development P}

def zoom (x : Cell b) (t s : ℝ) := move x (cuspScale b.stop t * s)

def innerSpacing (q : Chart) (x : Cell b) (t s : ℝ) : ℝ :=
  level b q t (zoom x t s) / (cuspScale b.stop t)^2

def innerPosition (q : Chart) (x : Cell b) (t s : ℝ) : ℝ :=
  (q.Φ (event t (zoom x t s)) - q.Φ (event t x)) / (cuspScale b.stop t)^3

def innerState (q : Chart) (x : Cell b) (t s : ℝ) : State :=
  (cuspScale b.stop t)⁻¹ • (q.U (event t (zoom x t s)) - q.U (event t x))

theorem zero_interior (h : Dynamics D₀ b q c Y X f v d e g₃) (hx : x ∈ zeros f) :
    interval x ∈ 𝓝 (0:ℝ) := by
  obtain ⟨_,V,hV,hsub,_⟩ := h.cubic x hx
  exact mem_of_superset hV hsub

namespace Until
variable (w : Until b q c Y)
include w

theorem inner_jet_derivative (β : Word) {t s : ℝ} (ht : t ∈ Ico b.start b.stop)
    (hs : cuspScale b.stop t*s ∈ interval x) :
    HasDerivAt (fun u => values b q β t (zoom x t u))
      (cuspScale b.stop t • values b q (normalIndex::β) t (zoom x t s)) s := by
  let r := cuspScale b.stop t
  have hd := (w.smooth ht (zoom x t s)).packed
  have hd' : HasDerivAt (fun a => values b q β t (move x a))
      (values b q (normalIndex::β) t (zoom x t s)) (r*s) := by
    change HasDerivAt (fun a => jet β (state q) (event t (move x a)))
      (jet (normalIndex::β) (state q) (event t (zoom x t s))) (r*s)
    rw [jet_cons,commute hd]
    exact derive hs ((jet_smooth hd β).differentiableAt (by simp))
  have hr : HasDerivAt (fun u => r*u) r s := by simpa using (hasDerivAt_id' s).const_mul r
  exact hd'.scomp s hr

theorem inner_spacing_derivative (β : Word) {t s : ℝ} (ht : t ∈ Ico b.start b.stop)
    (hs : cuspScale b.stop t*s ∈ interval x) :
    HasDerivAt (fun u => spacingMap (values b q β t (zoom x t u)))
      (cuspScale b.stop t * spacingMap (values b q (normalIndex::β) t (zoom x t s))) s := by
  have h := spacingMap.hasFDerivAt.comp_hasDerivAt s (w.inner_jet_derivative β ht hs)
  rw [map_smul,smul_eq_mul] at h
  exact h

theorem center_ratio {β : Word} {l : ℝ} (h₀ : spacingMap (f x) = 0)
    (ht : TendstoUniformly (values b q β) f (𝓝[<] b.stop))
    (hd : Tendsto (fun t => spacingMap (values b q (none::β) t x)) (𝓝[<] b.stop) (𝓝 l)) :
    Tendsto (fun t => spacingMap (values b q β t x) / (b.stop-t)) (𝓝[<] b.stop) (𝓝 (-l)) := by
  have hlim := spacingMap.continuous.continuousAt.tendsto.comp (ht.tendsto_at x)
  rw [h₀] at hlim
  have hder : ∀ᶠ t in 𝓝[<] b.stop, HasDerivAt
      (fun u => spacingMap (values b q β u x)) (spacingMap (values b q (none::β) t x)) t := by
    filter_upwards [Ico_mem_nhdsLT w.before] with t he
    exact spacingMap.hasFDerivAt.comp_hasDerivAt t (Sobolev.path_deriv (w.smooth he x) β)
  exact PlaneRate.ratio hlim (hder.mono fun _ h => h.differentiableAt)
    (hd.congr' (hder.mono fun _ h => h.deriv.symm))

theorem inner_first_limit (h : Dynamics D₀ b q c Y X f v d e g₃)
    (hx : x ∈ zeros f) (hR : 0 < R) :
    TendstoUniformlyOn
      (fun t s => spacingMap (values b q first t (zoom x t s)) / cuspScale b.stop t)
      (fun s => (e x).2.1.1 * s) (𝓝[<] b.stop) (Icc (-R) R) := by
  have hI := zero_interior h hx
  have hm : ContinuousAt (move x) 0 := (move_cont x).continuousAt hI
  have h₀ : fieldJ f x 0 = 0 := by
    simpa only [fieldJ,move_zero] using (show (f x).2.1.1 = 0 from hx)
  have hd : fieldJ d x 0 = 0 :=
    stationary hI (fun _ hs => w.spacingDerivative h.face.limit h.spatial.one hs)
      h₀ (fun s _ => h.face.nonneg (move x s))
  have hd' : spacingMap (d x) = 0 := by simpa only [fieldJ,move_zero] using hd
  obtain ⟨v₁,_,hv,_⟩ := w.trace (β := none::first) (by decide)
  have hr := w.center_ratio hd' h.spatial.one
    (show Tendsto (fun t => spacingMap (values b q (none::first) t x))
      (𝓝[<] b.stop) (𝓝 (spacingMap (v₁ x))) from
      spacingMap.continuous.continuousAt.tendsto.comp (hv.tendsto_at x))
  have he := spacingMap.uniformContinuous.comp_tendstoUniformly (h.spatial.two.comp (move x))
  have hc : ContinuousAt (fun s => spacingMap (e (move x s))) 0 :=
    spacingMap.continuous.continuousAt.comp ((h.spatial.curvature.continuousAt).comp hm)
  have hu := shrinking_limit he hc hR
  simp only [Function.comp_apply,move_zero] at hu
  refine uniform_primitive (G := fun t s => spacingMap (values b q second t (zoom x t s)))
    (g := fun _ => spacingMap (e x)) hR ?_ ?_ ?_ hu
  · filter_upwards [shrinking_interval hI hR b.stop,Ico_mem_nhdsLT w.before] with t hi ht
    intro s hs
    have hh := (w.inner_spacing_derivative first ht (hi s hs)).div_const (cuspScale b.stop t)
    rw [mul_div_cancel_left₀ _ (cuspScale_pos ht.2).ne'] at hh
    exact hh
  · intro s _
    simpa using (hasDerivAt_id' s).const_mul (e x).2.1.1
  · have ht := hr.mul (cuspScale_zero b.stop)
    rw [mul_zero] at ht
    simp only [zoom,mul_zero,move_zero]
    apply ht.congr'
    filter_upwards [Ico_mem_nhdsLT w.before] with t hT
    have hn := (cuspScale_pos hT.2).ne'
    rw [← cuspScale_sq hT.2]
    field_simp
    ring

theorem inner_spacing_limit (h : Dynamics D₀ b q c Y X f v d e g₃)
    (hx : x ∈ zeros f) (hR : 0 < R) :
    TendstoUniformlyOn (innerSpacing q x)
      (spacingProfile (-(v x).2.1.1) (e x).2.1.1) (𝓝[<] b.stop) (Icc (-R) R) := by
  have hI := zero_interior h hx
  refine uniform_primitive hR ?_ ?_ ?_ (w.inner_first_limit h hx hR)
  · filter_upwards [shrinking_interval hI hR b.stop,Ico_mem_nhdsLT w.before] with t hi ht
    intro s hs
    have hh := (w.inner_spacing_derivative [] ht (hi s hs)).div_const (cuspScale b.stop t ^ 2)
    have hn := (cuspScale_pos ht.2).ne'
    rw [show ∀ a : ℝ, cuspScale b.stop t * a / cuspScale b.stop t ^ 2 =
        a / cuspScale b.stop t by intro a; field_simp; ring] at hh
    exact hh
  · intro s _
    unfold spacingProfile
    convert ((((hasDerivAt_id' s).pow 2).const_mul (e x).2.1.1).div_const 2).const_add
      (-(v x).2.1.1) using 1
    ring
  · have hc := w.center_ratio (β := []) (f := f) (x := x) (show spacingMap (f x) = 0 from hx)
      h.face.limit (l := (v x).2.1.1) (h.face.time.tendsto_at x).snd_nhds.fst_nhds.fst_nhds
    simp only [spacingProfile,pow_two,mul_zero,zero_div,add_zero]
    apply hc.congr'
    filter_upwards [Ico_mem_nhdsLT w.before] with t ht
    simp only [innerSpacing,zoom,mul_zero,move_zero,cuspScale_sq ht.2]
    rfl

theorem inner_position_limit (h : Dynamics D₀ b q c Y X f v d e g₃)
    (hx : x ∈ zeros f) (hR : 0 < R) :
    TendstoUniformlyOn (innerPosition q x)
      (positionProfile (-(v x).2.1.1) (e x).2.1.1) (𝓝[<] b.stop) (Icc (-R) R) := by
  have hI := zero_interior h hx
  refine uniform_primitive hR ?_ ?_ ?_ (w.inner_spacing_limit h hx hR)
  · filter_upwards [shrinking_interval hI hR b.stop,Ico_mem_nhdsLT w.before] with t hi ht
    intro s hs
    let r := cuspScale b.stop t
    have hn : r ≠ 0 := (cuspScale_pos ht.2).ne'
    have hd : HasDerivAt (fun a => q.Φ (event t (move x a)))
        (level b q t (zoom x t s)) (r*s) :=
      derive (F := q.Φ) (hi s hs) ((w.smooth ht (zoom x t s)).graph.differentiableAt (by simp))
    have hr : HasDerivAt (fun a => r*a) r s := by simpa using (hasDerivAt_id' s).const_mul r
    have hh := ((hd.scomp s hr).sub_const (q.Φ (event t x))).div_const (r^3)
    rw [smul_eq_mul,show ∀ b : ℝ, r*b/r^3 = b/r^2 by intro b; field_simp; ring] at hh
    exact hh
  · intro s _
    unfold positionProfile spacingProfile
    convert ((hasDerivAt_id' s).const_mul (-(v x).2.1.1)).add
      ((((hasDerivAt_id' s).pow 3).const_mul (e x).2.1.1).div_const 6) using 1
    ring
  · simp [innerPosition,zoom,positionProfile]

omit w in
theorem inner_label_limit (h : Dynamics D₀ b q c Y X f v d e g₃)
    (hx : x ∈ zeros f) (hR : 0 < R) :
    TendstoUniformlyOn (fun t s => (values b q first t (zoom x t s)).1)
      (fun _ => (d x).1) (𝓝[<] b.stop) (Icc (-R) R) := by
  let π : Q →L[ℝ] State := ContinuousLinearMap.fst ℝ State _
  have hm : ContinuousAt (move x) 0 := (move_cont x).continuousAt (zero_interior h hx)
  have he := π.uniformContinuous.comp_tendstoUniformly (h.spatial.one.comp (move x))
  have hc : ContinuousAt (fun s => π (d (move x s))) 0 :=
    π.continuous.continuousAt.comp (h.spatial.next.continuousAt.comp hm)
  have hu := shrinking_limit he hc hR
  simp only [Function.comp_apply,move_zero] at hu
  exact hu

theorem inner_state_limit (h : Dynamics D₀ b q c Y X f v d e g₃)
    (hx : x ∈ zeros f) (hR : 0 < R) :
    TendstoUniformlyOn (innerState q x) (fun s => s • (d x).1)
      (𝓝[<] b.stop) (Icc (-R) R) := by
  have hI := zero_interior h hx
  refine uniform_primitive hR ?_ ?_ ?_ (inner_label_limit h hx hR)
  · filter_upwards [shrinking_interval hI hR b.stop,Ico_mem_nhdsLT w.before] with t hi ht
    intro s hs
    let π : Q →L[ℝ] State := ContinuousLinearMap.fst ℝ State _
    have hh := π.hasFDerivAt.comp_hasDerivAt s (w.inner_jet_derivative [] ht (hi s hs))
    rw [map_smul] at hh
    have hd := (hh.sub_const (q.U (event t x))).const_smul (cuspScale b.stop t)⁻¹
    rw [inv_smul_smul₀ (cuspScale_pos ht.2).ne'] at hd
    exact hd
  · intro s _
    simpa using (hasDerivAt_id' s).smul_const (d x).1
  · simp [innerState,zoom]

theorem inner_physical_derivative_uniform (a : Realized P b q) (hd : Greatest D₀)
    (h : Dynamics D₀ b q c Y X f v d e g₃)
    (hx : x ∈ zeros f) (hc : 0 < c) (hR : 0 < R) :
    TendstoUniformlyOn (fun t s => (b.stop-t) • matrix D₀ q (zoom x t s) t db)
      (fun s => (spacingProfile (-(v x).2.1.1) (e x).2.1.1 s)⁻¹ • (d x).1)
      (𝓝[<] b.stop) (Icc (-R) R) := by
  have hj : Continuous (spacingProfile (-(v x).2.1.1) (e x).2.1.1) := by
    unfold spacingProfile
    fun_prop
  refine (uniform_inverse_smul isCompact_Icc (w.inner_spacing_limit h hx hR) hj
    (spacingProfile_pos (hc.trans_le (h.face.rate x).1) (h.cubic x hx).1)
    (inner_label_limit h hx hR)).congr ?_
  filter_upwards [Ico_mem_nhdsLT w.before] with t ht
  intro s _
  let y := zoom x t s
  have H := w.smooth ht y
  have hp := H.valid.positive.ne'
  have hu := Chart.physical_quot (H.valid.graph.differentiableAt (by decide))
    (H.valid.solution.differentiableAt (by decide)) hp
  have hm := (a.inside hd ht y).2.fderiv_eq (𝕜 := ℝ)
  have hπ := jet_linear H.packed (ContinuousLinearMap.fst ℝ State _) first
  change jet first q.U (event t y) = (values b q first t y).1 at hπ
  change (q.J (event t y)/cuspScale b.stop t^2)⁻¹ • (values b q first t y).1 =
    (b.stop-t) • fderiv ℝ D₀.sol (ray q y t) db
  rw [← hπ,← hm,cuspScale_sq ht.2,inv_div]
  change ((b.stop-t)/q.J (event t y)) • PressureRows.D db q.U (event t y) =
    (b.stop-t) • PressureRows.D db q.u (q.graph (event t y))
  rw [← hu,PressureRows.Frame.quot,Chart.F_eq hp,smul_smul,div_eq_mul_inv]
  rfl

theorem inner_physical_derivative (a : Realized P b q) (hd : Greatest D₀)
    (h : Dynamics D₀ b q c Y X f v d e g₃)
    (hx : x ∈ zeros f) (hc : 0 < c) (s : ℝ) :
    Tendsto (fun t => (b.stop-t) • matrix D₀ q (zoom x t s) t db) (𝓝[<] b.stop)
      (𝓝 ((spacingProfile (-(v x).2.1.1) (e x).2.1.1 s)⁻¹ • (d x).1)) := by
  have hR : 0 < |s|+1 := by positivity
  have hs : s ∈ Icc (-(|s|+1)) (|s|+1) :=
    abs_le.mp (le_add_of_nonneg_right zero_le_one)
  exact (w.inner_physical_derivative_uniform a hd h hx hc hR).tendsto_at hs

/-- The derivative in the label variable is fixed by the physical pole
at the center. This identifies the profile without a choice of amplitude. -/
theorem center_direction (a : Realized P b q) (hd : Greatest D₀)
    (h : Dynamics D₀ b q c Y X f v d e g₃) (hx : x ∈ zeros f) (hc : 0 < c) :
    (d x).1 = q.e.vector ((f x).1,(f x).2.1.2) := by
  have h₁ := w.inner_physical_derivative a hd h hx hc 0
  have h₂ := (ContinuousLinearMap.apply ℝ State db).continuous.continuousAt.tendsto.comp
    (h.coefficient x hx).2
  simp only [zoom,mul_zero,move_zero,spacingProfile,pow_two,zero_div,add_zero] at h₁
  have h₂' : Tendsto (fun t => (b.stop-t) • matrix D₀ q x t db) (𝓝[<] b.stop)
      (𝓝 (Sobolev.poleMatrix q (f x) (v x) db)) := h₂
  have he := tendsto_nhds_unique h₁ h₂'
  rw [Sobolev.poleMatrix,ContinuousLinearMap.smulRight_apply,Sobolev.conormal_db,
    one_smul,Sobolev.pole] at he
  exact (smul_right_injective State (inv_ne_zero (hc.trans_le (h.face.rate x).1).ne')) he

end Until

/-- The state is evaluated in the unique greatest classical development.
The pressure chart only specifies the sampling points. -/
def innerPhysicalState (D₀ : Development P) (q : Chart) (x : Cell b) (t s : ℝ) :=
  (cuspScale b.stop t)⁻¹ • (D₀.sol (ray q (zoom x t s) t) - D₀.sol (ray q x t))

/-- Each limit is taken at an arbitrary member of the contact set. -/
structure InnerProfile (D₀ : Development P) (q : Chart) (x : Cell b)
    (a k : ℝ) (V : State) : Prop where
  compression : 0 < a
  curvature : 0 < k
  direction : V ≠ 0
  increasing : StrictMono (positionProfile a k)
  spacing : ∀ R > 0, TendstoUniformlyOn (innerSpacing q x) (spacingProfile a k)
    (𝓝[<] b.stop) (Icc (-R) R)
  position : ∀ R > 0, TendstoUniformlyOn (innerPosition q x) (positionProfile a k)
    (𝓝[<] b.stop) (Icc (-R) R)
  state : ∀ R > 0, TendstoUniformlyOn (innerPhysicalState D₀ q x) (fun s => s • V)
    (𝓝[<] b.stop) (Icc (-R) R)
  derivative : ∀ s : ℝ, Tendsto (fun t => (b.stop-t) • matrix D₀ q (zoom x t s) t db)
    (𝓝[<] b.stop) (𝓝 ((spacingProfile a k s)⁻¹ • V))

theorem Until.inner_profile (w : Until b q c Y) (a : Realized P b q)
    (hd : Greatest D₀) (h : Dynamics D₀ b q c Y X f v d e g₃) (hx : x ∈ zeros f)
    (hc : 0 < c) : InnerProfile D₀ q x (-(v x).2.1.1) (e x).2.1.1
      (q.e.vector ((f x).1,(f x).2.1.2)) := by
  have hu := hc.trans_le (h.face.rate x).1
  have hk := (h.cubic x hx).1
  have hV := w.center_direction a hd h hx hc
  refine ⟨hu,hk,?_,positionProfile_strictMono hu hk,fun _ => w.inner_spacing_limit h hx,
    fun _ => w.inner_position_limit h hx,?_,?_⟩
  · intro hz
    apply (h.coefficient x hx).1
    ext z
    simp [Sobolev.poleMatrix,Sobolev.pole,hz]
  · intro R hR
    rw [← hV]
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (w.inner_state_limit h hx hR) ε he,
      Ico_mem_nhdsLT w.before] with t ht hT
    intro s hs
    have hg (y : Cell b) : D₀.sol (ray q y t) = q.U (event t y) :=
      (a.inside hd hT y).2.eq_of_nhds.symm
    unfold innerPhysicalState
    rw [hg,hg]
    exact ht s hs
  · intro s
    rw [← hV]
    exact w.inner_physical_derivative a hd h hx hc s

def FormsWithProfile (D₀ : Development P) (b : Box) (q : Chart) (c Y : ℝ) : Prop :=
  ∃ X f v d e g₃, Dynamics D₀ b q c Y X f v d e g₃ ∧ (zeros f).Nonempty ∧
    ∀ x ∈ zeros f, InnerProfile D₀ q x (-(v x).2.1.1) (e x).2.1.1
      (q.e.vector ((f x).1,(f x).2.1.2))

theorem FormsWithProfile.forms (h : FormsWithProfile D₀ b q c Y) : Forms D₀ b q c Y := by
  obtain ⟨X,f,v,d,e,g₃,h₀,h₁,_⟩ := h
  exact ⟨X,f,v,d,e,g₃,h₀,h₁⟩

theorem Until.forms_with_profile (w : Until b q c Y) (a : Realized P b q)
    (hd : Greatest D₀) (hc : 0 < c) (h : Forms D₀ b q c Y) :
    FormsWithProfile D₀ b q c Y := by
  obtain ⟨X,f,v,d,e,g₃,hh,hn⟩ := h
  exact ⟨X,f,v,d,e,g₃,hh,hn,fun _ hx => w.inner_profile a hd hh hx hc⟩

/-- A physical observation point at a prescribed longitudinal distance
from the incoming center. The two transverse coordinates stay fixed. -/
def physicalPoint (q : Chart) (x : Cell b) (t y : ℝ) : Point :=
  ray q x t + (cuspScale b.stop t ^ 3 * y) • db

def physicalState (D₀ : Development P) (q : Chart) (x : Cell b) (t y : ℝ) : State :=
  (cuspScale b.stop t)⁻¹ • (D₀.sol (physicalPoint q x t y) - D₀.sol (ray q x t))

def physicalDerivative (D₀ : Development P) (q : Chart) (x : Cell b) (t y : ℝ) : State :=
  (b.stop - t) • fderiv ℝ D₀.sol (physicalPoint q x t y) db

theorem physicalPoint_eq {t s : ℝ} (ht : t < b.stop)
    (hs : cuspScale b.stop t*s ∈ interval x) :
    physicalPoint q x t (innerPosition q x t s) = ray q (zoom x t s) t := by
  unfold physicalPoint innerPosition ray PressureRows.Chart.graph
  rw [mul_div_cancel₀ _ (pow_ne_zero 3 (cuspScale_pos ht).ne')]
  unfold zoom
  rw [line_eq hs]
  change _ = event t x + (cuspScale b.stop t*s) • db +
    (q.Φ (event t x + (cuspScale b.stop t*s) • db) -
      PressureRows.label (event t x + (cuspScale b.stop t*s) • db)) • db
  rw [map_add,map_smul,PressureRows.label_b,smul_eq_mul,mul_one]
  rw [add_assoc,add_assoc,← add_smul,← add_smul]
  congr 2
  ring_nf
  rfl

namespace Until
variable (w : Until b q c Y)
include w

theorem position_continuous (hi : interval x ∈ 𝓝 (0:ℝ)) (hR : 0 < R) :
    ∀ᶠ t in 𝓝[<] b.stop, ContinuousOn (innerPosition q x t) (Icc (-R) R) := by
  filter_upwards [shrinking_interval hi hR b.stop,Ico_mem_nhdsLT w.before] with t hs ht
  intro s hs'
  have hd : HasDerivAt (fun a => q.Φ (event t (move x a)))
      (level b q t (zoom x t s)) (cuspScale b.stop t*s) :=
    derive (F := q.Φ) (hs s hs') ((w.smooth ht (zoom x t s)).graph.differentiableAt (by simp))
  have hr : HasDerivAt (fun a => cuspScale b.stop t*a) (cuspScale b.stop t) s := by
    simpa using (hasDerivAt_id' s).const_mul (cuspScale b.stop t)
  exact (((hd.scomp s hr).sub_const (q.Φ (event t x))).div_const
    (cuspScale b.stop t ^ 3)).continuousAt.continuousWithinAt

end Until

structure PhysicalProfile (D₀ : Development P) (q : Chart) (x : Cell b)
    (a k : ℝ) (V : State) : Prop extends InnerProfile D₀ q x a k V where
  covered : ∀ R > 0, ∀ᶠ t in 𝓝[<] b.stop, ∀ y ∈ Icc (-R) R,
    physicalPoint q x t y ∈ D₀.dom
  value : ∀ R > 0, TendstoUniformlyOn (physicalState D₀ q x)
    (fun y => inversePosition a k y • V) (𝓝[<] b.stop) (Icc (-R) R)
  slope : ∀ R > 0, TendstoUniformlyOn (physicalDerivative D₀ q x)
    (fun y => (spacingProfile a k (inversePosition a k y))⁻¹ • V)
    (𝓝[<] b.stop) (Icc (-R) R)

theorem Until.physical_profile (w : Until b q c Y) (a : Realized P b q)
    (hd : Greatest D₀) (h : Dynamics D₀ b q c Y X f v d e g₃) (hx : x ∈ zeros f)
    (hc : 0 < c) : PhysicalProfile D₀ q x (-(v x).2.1.1) (e x).2.1.1
      (q.e.vector ((f x).1,(f x).2.1.2)) := by
  have H := w.inner_profile a hd h hx hc
  have hi := zero_interior h hx
  have hcont := fun L hL => w.position_continuous hi (R := L) hL
  have hinv := inversePosition_left H.compression H.curvature
  have hI := inversePosition_continuous H.compression H.curvature
  refine ⟨H,?_,?_,?_⟩
  · intro L hL
    obtain ⟨M,hM,hc'⟩ := image_covers H.compression H.curvature hL H.position hcont
    filter_upwards [hc',shrinking_interval hi hM b.stop,Ico_mem_nhdsLT w.before] with t ht hs hT
    intro y hy
    obtain ⟨s,hst,rfl⟩ := ht hy
    rw [physicalPoint_eq hT.2 (hs s hst)]
    exact h.incoming t hT _
  · intro L hL
    apply uniform_image H.compression H.curvature hL H.position hcont
      (hI.smul continuous_const)
    intro M hM
    simp only [Function.comp_apply,hinv _]
    apply (H.state M hM).congr
    filter_upwards [shrinking_interval hi hM b.stop,Ico_mem_nhdsLT w.before] with t hs hT
    intro s hst
    simp only [physicalState,innerPhysicalState,physicalPoint_eq (q := q) hT.2 (hs s hst)]
  · intro L hL
    have hj : Continuous (spacingProfile (-(v x).2.1.1) (e x).2.1.1) := by
      unfold spacingProfile
      fun_prop
    apply uniform_image H.compression H.curvature hL H.position hcont
      (((hj.comp hI).inv₀ fun _ => (spacingProfile_pos H.compression H.curvature _).ne').smul
        continuous_const)
    intro M hM
    simp only [Function.comp_apply,hinv _]
    rw [← w.center_direction a hd h hx hc]
    apply (w.inner_physical_derivative_uniform a hd h hx hc hM).congr
    filter_upwards [shrinking_interval hi hM b.stop,Ico_mem_nhdsLT w.before] with t hs hT
    intro s hst
    simp only [physicalDerivative,matrix,physicalPoint_eq (q := q) hT.2 (hs s hst)]

/-- The two limits above are the state and its derivative in the
same physical variable. Relative differentiability of the development
is sufficient since the incoming time is strictly positive. -/
theorem physicalState_deriv {t y : ℝ} (ht : 0 < t) (hT : t < b.stop)
    (hi : physicalPoint q x t y ∈ D₀.dom) :
    HasDerivAt (physicalState D₀ q x t) (physicalDerivative D₀ q x t y) y := by
  have htime : 0 < Cartesian.time 2 (physicalPoint q x t y) := by
    rw [physicalPoint,ray,Chart.graph,add_assoc,← add_smul,time_shift]
    exact ht
  have hsol := ((D₀.smooth _ hi).contDiffAt
    (FullBoundary.world_nhds htime)).differentiableAt (by decide)
  let r := cuspScale b.stop t
  have hp : HasDerivAt (physicalPoint q x t) (r^3 • db) y := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' y).const_mul (r^3)).smul_const db).const_add (ray q x t))
  have hh := ((hsol.hasFDerivAt.comp_hasDerivAt y hp).sub_const
    (D₀.sol (ray q x t))).const_smul r⁻¹
  have hs : r⁻¹ * r^3 = b.stop-t := by
    rw [pow_succ,mul_comm (r^2),← mul_assoc,inv_mul_cancel₀ (cuspScale_pos hT).ne',one_mul]
    exact cuspScale_sq hT
  rw [map_smul,smul_smul,hs] at hh
  exact hh

theorem PhysicalProfile.derivatives {a k : ℝ} {V : State}
    (H : PhysicalProfile D₀ q x a k V) (ht : 0 < b.start) (hR : 0 < R) :
    (∀ᶠ t in 𝓝[<] b.stop, ∀ y ∈ Icc (-R) R,
      HasDerivAt (physicalState D₀ q x t) (physicalDerivative D₀ q x t y) y) ∧
    ∀ y : ℝ, HasDerivAt (fun z => inversePosition a k z • V)
      ((spacingProfile a k (inversePosition a k y))⁻¹ • V) y := by
  refine ⟨?_,fun y => (inversePosition_deriv H.compression H.curvature y).smul_const V⟩
  filter_upwards [H.covered R hR, Ioo_mem_nhdsLT (ht.trans_le b.time)] with t hi hT
  exact fun y hy => physicalState_deriv hT.1 hT.2 (hi y hy)

/-- Every zero has the physical profile with parameters read from
the same terminal trace. No spatial isolation of the zero is assumed. -/
theorem Until.forms_with_physical_profile (w : Until b q c Y) (a : Realized P b q)
    (hd : Greatest D₀) (hc : 0 < c) (h : Forms D₀ b q c Y) :
    ∃ X f v d e g₃, Dynamics D₀ b q c Y X f v d e g₃ ∧ (zeros f).Nonempty ∧
      ∀ x ∈ zeros f, PhysicalProfile D₀ q x (-(v x).2.1.1) (e x).2.1.1
        (q.e.vector ((f x).1,(f x).2.1.2)) := by
  obtain ⟨X,f,v,d,e,g₃,hh,hn⟩ := h
  exact ⟨X,f,v,d,e,g₃,hh,hn,fun _ hx => w.physical_profile a hd hh hx hc⟩

end MHDFourCusp.MHD.PressureWord.TerminalTrace
