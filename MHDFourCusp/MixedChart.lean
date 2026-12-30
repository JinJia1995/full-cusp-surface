import MHDFourCusp.MixedJet
import MHDFourCusp.BootstrapRegion

/-!
# Recovery in the label and the equations for the strong variables

A site consists of one characteristic, a time interval from the entry
slice and a point on this interval. The estimates are uniform over all
such sites. The only high derivatives in the assumptions are the pure
time derivatives of the weak waves throughout the strip and the pure
label derivatives of the two strong variables at entry.

We use the smooth function 1/(λⱼ-λᵢ) of the state wherever j differs
from i. No reciprocal of the spacing occurs.
-/
set_option autoImplicit false
namespace MHDFourCusp.Mixed
open Set Filter Topology MHD MHD.PlaneEquations
open PureTime (SmoothState)
open scoped ContDiff
noncomputable section

structure Parameters where
  i : Family
  N : ℕ
  K : Set State
  B : ℝ
  I : ℝ
  L : ℝ
  compact : IsCompact K
  admissible : K ⊆ oblique
  bound : 0 ≤ B
  initial : 0 ≤ I
  length : 0 ≤ L

/-- Pure label bounds at the initial section. These use the physical
amplitude and spacing in the characteristic chart. -/
structure LabelEntry (N : ℕ) (I ε : ℝ) (v J : Scalar) (r a : ℝ) : Prop where
  amplitude : ∀ k ≤ N, |label k v (r,a)| ≤ I * ε
  spacing : ∀ k ≤ N, |label k J (r,a)| ≤ I

structure Site (c : Parameters) where
  U : Field
  X : Scalar
  b : ℝ
  a : ℝ
  r : ℝ
  t : ℝ
  y : ℝ
  p : ℕ
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ 1
  order : 1 ≤ p
  length : t-r ≤ c.L/ε
  here : y ∈ Icc r t
  sol : ∀ u ∈ Icc r t, SolutionAt b U (Interaction.graph X (u,a))
  ray : ∀ u ∈ Icc r t, CharacteristicAt c.i U X (u,a)
  smoothU : ∀ u ∈ Icc r t, ∀ᶠ z in 𝓝 (Interaction.graph X (u,a)), ContDiffAt ℝ ∞ U z
  smoothX : ∀ u ∈ Icc r t, Local X (u,a)
  state : ∀ u ∈ Icc r t, pulled U X (u,a) ∈ c.K
  prior : ∀ u ∈ Icc r t, WeakEstimate.RawStrip c.i U X (u,a) c.N p c.B ε
  entry : LabelEntry c.N c.I ε (amplitude c.i U X) (Interaction.spacing X) r a

variable {c : Parameters} {q m n k : ℕ}

namespace Site
instance : Sample (Site c) where pt s := (s.y,s.a)

def move (s : Site c) {u} (hu : u ∈ Icc s.r s.t) : Site c := {s with y := u, here := hu}

def V (s : Site c) := pulled s.U s.X
def J (s : Site c) := Interaction.spacing s.X
def v (s : Site c) := amplitude c.i s.U s.X
def W (j : Family) (s : Site c) := weak c.i s.U s.X j
def val (a : State → ℝ) (s : Site c) := a ∘ s.V
def η (s : Site c) := s.ε^s.p

variable (s : Site c)

theorem η_nonneg : 0 ≤ s.η := pow_nonneg s.pos.le _
theorem η_le : s.η ≤ s.ε := by
  simpa using pow_le_pow_of_le_one s.pos.le s.small s.order

def input : PureTime.Input c.K c.N c.B :=
  (s.prior s.y s.here).input s.pos.le s.small s.order
    (s.sol _ s.here) (s.ray _ s.here) (s.smoothU _ s.here).self_of_nhds
    (s.smoothX _ s.here).here (s.state _ s.here)

theorem near : ∀ᶠ z in 𝓝 (pt s), CharacteristicAt c.i s.U s.X z ∧
    SolutionAt s.b s.U (Interaction.graph s.X z) ∧
    ContDiffAt ℝ ∞ s.U (Interaction.graph s.X z) ∧ ContDiffAt ℝ ∞ s.X z := by
  have hu := s.input.graph_smooth.continuousAt.eventually (s.smoothU _ s.here)
  have hx : ∀ᶠ z in 𝓝 (pt s), ContDiffAt ℝ ∞ s.X z := s.smoothX _ s.here
  filter_upwards [s.input.near,hu,hx] with z h hz hx'
  exact ⟨h.1,h.2,hz,hx'⟩

theorem smooth_val {a : State → ℝ} (ha : SmoothState a) : Local (val a s) (pt s) := by
  unfold Local
  filter_upwards [s.near] with z hz
  exact (ha _ hz.2.1.admissible).comp (f := s.V) z
    (hz.2.2.1.comp _ (contDiffAt_fst.prodMk hz.2.2.2))

theorem smooth_J : Local s.J (pt s) := (s.smoothX _ s.here).deriv _

theorem smooth_v : Local s.v (pt s) := by
  unfold Local
  filter_upwards [s.near, show ∀ᶠ z in 𝓝 (pt s), Commuted.Smooth s.J z from s.smooth_J]
    with z hz hj
  have hd := (hz.2.2.1.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : Point)))
  exact hj.mul ((((magnetosonicRow_smooth c.i hz.2.1.admissible).comp _
    hz.2.2.1).clm_apply hd).comp _ (contDiffAt_fst.prodMk hz.2.2.2))

theorem smooth_W (j : Family) : Local (W j s) (pt s) := by
  by_cases hj : j = c.i
  · subst j
    rw [W,weak_self]
    exact Eventually.of_forall fun _ => contDiffAt_const
  unfold Local
  filter_upwards [s.near] with z hz
  exact (hz.1.transport hz.2.1 hj hz.2.2.1 hz.2.2.2).smoothW

end Site

open Site (val W η)

def colDeriv (a : State → ℝ) (j : Family) (u : State) :=
  fderiv ℝ a u (column j u)

theorem colDeriv_smooth {a : State → ℝ} (ha : SmoothState a) (j : Family) :
    SmoothState (colDeriv a j) := fun u hu =>
  ((ha u hu).fderiv_right (m := ∞) (by simp)).clm_apply (column_smooth j hu)

def inverseGap (i j : Family) (u : State) := (eigenvalue j u - eigenvalue i u)⁻¹

theorem inverseGap_smooth {i j : Family} (hj : j ≠ i) :
    SmoothState (inverseGap i j) := fun _ hu =>
  ((eigenvalue_smooth j hu).sub (eigenvalue_smooth i hu)).inv
    (sub_ne_zero.mpr ((eigenvalue_injective hu).ne hj))

theorem Site.val_label (s : Site c) {a : State → ℝ} (ha : SmoothState a) :
    Commuted.L (val a s) =ᶠ[𝓝 (pt s)] fun z =>
      val (colDeriv a c.i) s z * s.v z +
        s.J z * ∑ j, val (colDeriv a j) s z * W j s z := by
  filter_upwards [s.near] with z hz
  have hv : DifferentiableAt ℝ s.V z :=
    hz.2.1.diff.comp z (Interaction.graph_hasFDerivAt hz.1.diff).differentiableAt
  have hd := (ha _ hz.2.1.admissible).differentiableAt (by simp)
  unfold Commuted.L Commuted.D val
  rw [fderiv_comp z hd hv,ContinuousLinearMap.comp_apply,Site.V,(hz.1.state hz.2.1).2,
    map_add,map_smul,map_smul,map_sum]
  simp only [Function.comp_apply,Site.W,Site.J,Site.v,colDeriv,map_smul,smul_eq_mul]
  congr 1
  · ring
  · congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _


/-- In this block the only unknown slot will be the pure label
derivative of one strong variable at the largest order. -/
structure Regular (c : Parameters) (q m : ℕ) : Prop where
  coeff : ∀ {a : State → ℝ}, SmoothState a →
    Box q m (fun _ : Site c => 1) (val a)
  waves : ∀ j, Box q m (η (c := c)) (W j)

structure Strong (c : Parameters) (q m : ℕ) (w : Weight (Site c)) : Prop where
  J : Box q m w Site.J
  v : Box q m (fun s => w s * s.ε) Site.v

structure Cell (c : Parameters) (q m : ℕ) : Prop where
  reg : Regular c q m
  strong : Strong c q m (fun _ => 1)

variable {w : Weight (Site c)}

theorem Regular.restrict (h : Regular c q m) (hk : k ≤ q) (hn : n ≤ m) :
    Regular c k n :=
  ⟨fun ha => (h.coeff ha).restrict hk hn,fun j => (h.waves j).restrict hk hn⟩

theorem Strong.restrict (h : Strong c q m w) (hk : k ≤ q) (hn : n ≤ m) :
    Strong c k n w :=
  ⟨h.J.restrict hk hn,h.v.restrict hk hn⟩

theorem Cell.restrict (h : Cell c q m) (hk : k ≤ q) (hn : n ≤ m) :
    Cell c k n :=
  ⟨h.reg.restrict hk hn,h.strong.restrict hk hn⟩

theorem Cell.amplitude (h : Cell c q m) : Box q m (Site.ε (c := c)) Site.v := by
  simpa only [one_mul] using h.strong.v

/-- Pure time bounds are already available from the original bootstrap. -/
theorem pure (c : Parameters) (hm : m ≤ c.N) : Cell c 0 m := by
  obtain ⟨H,hh,hu⟩ := PureTime.uniform c.compact c.admissible c.bound c.N
  have hH := c.bound.trans hh
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨C,hc,hb⟩ := PureTime.coefficient (N := c.N) c.compact c.admissible c.bound
      (Nat.le_succ_of_le hm) ha
    refine ⟨fun s => s.smooth_val ha,fun _ => zero_le_one,C,hc,?_⟩
    intro s k hk
    rw [Nat.eq_zero_of_le_zero hk,mul_one]
    exact (hb s.input).jet
  · intro j
    refine ⟨fun s => s.smooth_W j,Site.η_nonneg,c.B,c.bound,?_⟩
    intro s k hk
    rw [Nat.eq_zero_of_le_zero hk]
    exact s.input.waves c.bound hm j
  · refine ⟨Site.smooth_J,fun _ => zero_le_one,H,hH,?_⟩
    intro s k hk
    rw [Nat.eq_zero_of_le_zero hk,mul_one]
    exact ⟨s.smooth_J.here,fun n hn =>
      (hu s.input).strong.J.bound n (Nat.le_succ_of_le (hn.trans hm))⟩
  · refine ⟨Site.smooth_v,fun s => mul_nonneg zero_le_one s.pos.le,H,hH,?_⟩
    intro s k hk
    rw [Nat.eq_zero_of_le_zero hk,one_mul]
    exact ⟨s.smooth_v.here,fun n hn =>
      (hu s.input).strong.v.bound n (Nat.le_succ_of_le (hn.trans hm))⟩

/-- The two right hand sides depend linearly on the strong pair.
The multiplier w is retained in both estimates. -/
theorem Regular.forcing (h : Regular c q m) (hs : Strong c q m w) (j : Family) :
    Box q m (fun s => w s * s.ε * s.η) (fun s => weakSource c.i j s.U s.X) := by
  have ha (k) := (h.coeff (a := linear c.i j k) (fun _ hu => linear_smooth _ _ _ hu)).left
    (h.waves k)
  have hb (k l) := ((h.coeff (a := quadratic j k l) (fun _ hu => quadratic_smooth _ _ _ hu)).left
    (h.waves k)).mul (h.waves l)
  have h₁ := hs.v.mul (Box.sum Site.η_nonneg ha)
  have h₂ := hs.J.mul (Box.sum (fun s => mul_nonneg s.η_nonneg s.η_nonneg)
    (fun k => Box.sum (fun s => mul_nonneg s.η_nonneg s.η_nonneg) (hb k)))
  exact h₁.add (h₂.mono (fun s => by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s.η_le (hs.J.nonneg s))
      s.η_nonneg))

theorem Regular.strong_time (h : Regular c q m) (hs : Strong c q m w) :
    Box q m (fun s => w s * s.ε) (fun s => time s.J) ∧
    Box q m (fun s => w s * s.ε * s.η) (fun s => time s.v) := by
  have hg (j) := h.coeff (a := fun u => speedDerivative c.i u j)
    (fun _ hu => speedDerivative_smooth _ _ hu)
  have h₁ := (hg c.i).left hs.v
  have h₂ := hs.J.mul (Box.sum Site.η_nonneg (fun j => (hg j).left (h.waves j)))
  exact ⟨(h₁.add (h₂.mono (fun s => mul_le_mul_of_nonneg_left s.η_le
    (hs.J.nonneg s)))).congr (fun s => s.input.j_equation.symm),
    (h.forcing hs c.i).congr fun s => s.input.v_equation.symm⟩

theorem Regular.state_time (h : Regular c q m) {a : State → ℝ} (ha : SmoothState a) :
    Box q m (η (c := c)) (fun s => time (val a s)) := by
  have hb (j) := (h.coeff (ha.next c.i j)).left (h.waves j)
  exact (Box.sum Site.η_nonneg hb).congr fun s => (PureTime.differentiate s.input ha).symm

theorem Cell.state_label (h : Cell c q m) {a : State → ℝ} (ha : SmoothState a) :
    Box q m (Site.ε (c := c)) (fun s => Commuted.L (val a s)) := by
  have hg (j) := h.reg.coeff (colDeriv_smooth ha j)
  have h₁ := (hg c.i).left h.amplitude
  have h₂ := h.strong.J.left (Box.sum Site.η_nonneg (fun j => (hg j).left (h.reg.waves j)))
  exact (h₁.add (h₂.mono Site.η_le)).congr fun s => (s.val_label ha).symm


theorem Site.recover (s : Site c) {j : Family} (hj : j ≠ c.i) :
    Commuted.L (W j s) =ᶠ[𝓝 (pt s)] fun z =>
      val (inverseGap c.i j) s z *
        (weakSource c.i j s.U s.X z - s.J z * time (W j s) z) := by
  have ht := s.input.ray.transport s.input.sol (show j ≠ s.input.i from hj)
    s.input.smoothU s.input.smoothX
  filter_upwards [s.near,ht.equation] with z hz he
  have hg : gap c.i j s.U s.X z ≠ 0 :=
    sub_ne_zero.mpr ((eigenvalue_injective hz.2.1.admissible).ne hj)
  change s.J z * time (W j s) z + gap c.i j s.U s.X z * Commuted.L (W j s) z =
    weakSource c.i j s.U s.X z at he
  change _ = (gap c.i j s.U s.X z)⁻¹ * _
  rw [←he,add_comm,add_sub_cancel_right,inv_mul_cancel_left₀ hg]

/-- One label derivative of W uses one time derivative of W on
the right. The total highest order therefore stays unchanged. -/
theorem Cell.recover (h : Cell c q (m+1)) (j : Family) :
    Box q m (η (c := c)) (fun s => Commuted.L (W j s)) := by
  by_cases hj : j = c.i
  · subst j
    have hz : Box q m (η (c := c)) (fun _ _ => 0) :=
      Box.constant 0 Site.η_nonneg (fun s => by rw [abs_zero]; exact s.η_nonneg)
    apply hz.congr
    intro s
    filter_upwards with z
    simp [Site.W,Commuted.L,Commuted.D]
  have d := h.restrict le_rfl (Nat.le_succ m)
  have h₁ := (d.reg.forcing d.strong j).mono (b := η) (fun s => by
    rw [one_mul]
    exact mul_le_of_le_one_left s.η_nonneg s.small)
  have h₂ := d.strong.J.left (h.reg.waves j).dt
  exact ((d.reg.coeff (inverseGap_smooth hj)).left (h₁.sub h₂)).congr
    fun s => (s.recover hj).symm

theorem Cell.raise (h : Cell c q (m+1)) : Regular c (q+1) m := by
  have d := h.restrict le_rfl (Nat.le_succ m)
  exact ⟨fun ha => (d.reg.coeff ha).zero_label.raise
    ((d.state_label ha).mono Site.small),
    fun j => (d.reg.waves j).zero_label.raise (h.recover j)⟩

/-- Once the pure label derivative at order q is bounded, the two
ordinary differential equations give all remaining time orders. -/
theorem Cell.extend (h : Cell c q m) (hr : Regular c q (m+1)) :
    Cell c q (m+1) := by
  obtain ⟨hJ,hv⟩ := h.reg.strong_time h.strong
  refine ⟨hr,⟨(h.strong.J.restrict le_rfl (Nat.zero_le _)).extend
    (hJ.mono fun s => by simpa only [one_mul] using s.small),
    (h.strong.v.restrict le_rfl (Nat.zero_le _)).extend (hv.mono ?_)⟩⟩
  intro s
  exact mul_le_of_le_one_right (mul_nonneg zero_le_one s.pos.le) (s.η_le.trans s.small)

end
end MHDFourCusp.Mixed
