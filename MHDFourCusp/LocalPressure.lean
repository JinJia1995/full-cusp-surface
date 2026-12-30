import MHDFourCusp.PressureChart

/-!
# Local pressure coordinates from the Cartesian solution

Keep time and both periodic variables fixed and replace the longitudinal
coordinate by ℓ(u) - c. The differential is the identity plus a rank-one
map. Its kernel vanishes as soon as the longitudinal pressure derivative
is nonzero. The local inverse has the regularity of the solution.

We compute the spacing and the slopes directly in Cartesian variables.
This allows us to test the domain of the tilted characteristic branch
before any graph is constructed. Positivity alone gives the coordinate
map. Proximity to a flat oblique state identifies the magnetosonic branch.
-/

set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.MHD.PressureRows
open Filter Topology
open Divergence (Point Field Scalar dt SolvesAt)
open scoped ContDiff

/-- The state and all its first Cartesian derivatives at a point. -/
abbrev CartesianJet := State × (Point →L[ℝ] State)
def jetAt (u : Field) (x : Point) : CartesianJet := (u x,fderiv ℝ u x)

def pressureX (ℓ : Row) (q : CartesianJet) := ℓ (q.2 db)
def pressureY (ℓ : Row) (q : CartesianJet) : Slopes := fun i => ℓ (q.2 (dy i))
def tilt (ℓ : Row) (q : CartesianJet) : Slopes :=
  fun i => -pressureY ℓ q i / pressureX ℓ q

/-- The state and slopes entering the tilted pencil. -/
def input (ℓ : Row) (q : CartesianJet) : Args := (q.1,tilt ℓ q)

/-- The level origin c is constant throughout a chart. -/
def forward (u : Field) (ℓ : Row) (c : ℝ) (x : Point) : Point :=
  x + (ℓ (u x) - c - label x) • db

variable {u : Field} {x : Point} {ℓ : Row} {c : ℝ} {n : WithTop ℕ∞}

theorem forward_label (u : Field) (ℓ : Row) (c : ℝ) (x : Point) :
    label (forward u ℓ c x) = ℓ (u x) - c := by
  rw [forward,map_add,map_smul,label_b,smul_eq_mul,mul_one,add_sub_cancel]

theorem forward_smooth (hu : ContDiffAt ℝ n u x) (ℓ : Row) (c : ℝ) :
    ContDiffAt ℝ n (forward u ℓ c) x :=
  contDiffAt_id.add ((((ℓ.contDiff.contDiffAt.comp x hu).sub contDiffAt_const).sub
    label.contDiff.contDiffAt).smul contDiffAt_const)

theorem forward_D (hu : DifferentiableAt ℝ u x) (ℓ : Row) (c : ℝ) (a : Point) :
    HasD x a (forward u ℓ c) (a + (ℓ (D a u x) - label a) • db) := by
  have hi : HasD x a id a := ⟨differentiableAt_id,by simp [D]⟩
  have hp := ((HasD.eval hu a).linear ℓ).sub (HasD.const x a c)
  apply (hi.add ((hp.sub (hi.linear label)).smul (HasD.const x a db))).change
  rw [smul_zero,add_zero,sub_zero]

theorem forward_injective (hu : DifferentiableAt ℝ u x)
    (hp : pressureX ℓ (jetAt u x) ≠ 0) (c : ℝ) :
    Function.Injective (fderiv ℝ (forward u ℓ c) x) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  change D a (forward u ℓ c) x = 0 at ha
  rw [(forward_D hu ℓ c a).value] at ha
  obtain ⟨r,rfl⟩ : ∃ r : ℝ, a = r • db :=
    ⟨-(ℓ (D a u x) - label a),by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left ha⟩
  have he := congrArg label ha
  simp only [D,map_add,map_smul,label_b,smul_eq_mul,mul_one,map_zero] at he
  have hr := (mul_eq_zero.mp (show r * pressureX ℓ (jetAt u x) = 0 from by
    change r * ℓ (fderiv ℝ u x db) = 0
    linarith only [he])).resolve_right hp
  rw [hr,zero_smul]

namespace Chart

variable {g : Chart}

/-- Both inverse laws hold as germs, so different local constructions
at the same point determine the same map on a smaller neighborhood. -/
structure InverseAt (g : Chart) (c : ℝ) (x : Point) : Prop where
  smooth : ContDiffAt ℝ 2 g.Φ (forward g.u g.e.ℓ c x)
  left : ∀ᶠ p in 𝓝 x, g.graph (forward g.u g.e.ℓ c p) = p
  right : ∀ᶠ z in 𝓝 (forward g.u g.e.ℓ c x), forward g.u g.e.ℓ c (g.graph z) = z

theorem graph_label (g : Chart) (z : Point) : label (g.graph z) = g.Φ z := by
  rw [graph,map_add,map_smul,label_b,smul_eq_mul,mul_one,add_sub_cancel]

/-- First construct the inverse in the full Cartesian space. Its other
three coordinates remain fixed, so the single scalar Φ suffices. -/
theorem inverse_of_smooth (e : Eigen) (c : ℝ) (hn : 2 ≤ n) (hu : ContDiffAt ℝ n u x)
    (hp : pressureX e.ℓ (jetAt u x) ≠ 0) :
    ∃ Φ : Scalar, InverseAt ⟨u,Φ,e⟩ c x ∧ ContDiffAt ℝ n Φ (forward u e.ℓ c x) := by
  let H := forward u e.ℓ c
  have hH := forward_smooth hu e.ℓ c
  have hn₁ : 1 ≤ n := le_trans (by decide : (1 : WithTop ℕ∞) ≤ 2) hn
  obtain ⟨A,hA⟩ := Cusp.Branch.derivative_equiv _
    (forward_injective (hu.differentiableAt hn₁) hp c)
  have hd : HasFDerivAt H (A : Point →L[ℝ] Point) x := by
    rw [hA]
    exact (hH.differentiableAt hn₁).hasFDerivAt
  let G := hH.toPartialHomeomorph H hd hn₁
  have src : x ∈ G.source := hH.mem_toPartialHomeomorph_source hd hn₁
  have tgt : H x ∈ G.target := G.map_source src
  have hg : ContDiffAt ℝ n G.symm (H x) := hH.to_localInverse hd hn₁
  let Φ := fun z => label (G.symm z)
  let g : Chart := ⟨u,Φ,e⟩
  have hΦ : ContDiffAt ℝ n Φ (H x) := label.contDiff.contDiffAt.comp _ hg
  have hh (z) (hz : z ∈ G.target) : g.graph z = G.symm z := by
    have hr : H (G.symm z) = z := G.right_inv hz
    have hb := congrArg label hr
    rw [show H = forward u e.ℓ c from rfl,forward_label] at hb
    change z + (label (G.symm z) - label z) • db = G.symm z
    rw [← hb]
    conv_lhs => lhs; rw [← hr]
    change G.symm z + (e.ℓ (u (G.symm z)) - c - label (G.symm z)) • db +
      (label (G.symm z) - (e.ℓ (u (G.symm z)) - c)) • db = G.symm z
    rw [add_assoc,← add_smul,sub_add_sub_cancel,sub_self,zero_smul,add_zero]
  refine ⟨Φ,⟨hΦ.of_le hn,?_,?_⟩,hΦ⟩
  · filter_upwards [G.open_source.mem_nhds src] with p hp'
    exact (hh _ (G.map_source hp')).trans (G.left_inv hp')
  · filter_upwards [G.open_target.mem_nhds tgt] with z hz
    exact (congrArg H (hh z hz)).trans (G.right_inv hz)

theorem inverse (e : Eigen) (c : ℝ) (hu : ContDiffAt ℝ 2 u x)
    (hp : pressureX e.ℓ (jetAt u x) ≠ 0) : ∃ Φ : Scalar, InverseAt ⟨u,Φ,e⟩ c x := by
  obtain ⟨Φ,hΦ,_⟩ := inverse_of_smooth e c le_rfl hu hp
  exact ⟨Φ,hΦ⟩

namespace InverseAt
variable (h : g.InverseAt c x)
include h

theorem center : g.graph (forward g.u g.e.ℓ c x) = x := h.left.self_of_nhds

theorem anchor : g.Φ (forward g.u g.e.ℓ c x) = label x := by
  rw [← g.graph_label,h.center]

theorem state : g.U (forward g.u g.e.ℓ c x) = g.u x := by rw [U,h.center]

theorem coordinate : ∀ᶠ z in 𝓝 (forward g.u g.e.ℓ c x), g.e.ℓ (g.U z) = label z + c := by
  filter_upwards [h.right] with z hz
  have hc := congrArg label hz
  rw [forward_label] at hc
  exact sub_eq_iff_eq_add.mp hc

theorem graph_smooth : ContDiffAt ℝ 2 g.graph (forward g.u g.e.ℓ c x) :=
  contDiffAt_id.add ((h.smooth.sub label.contDiff.contDiffAt).smul contDiffAt_const)

theorem graph_tendsto :
    Tendsto g.graph (𝓝 (forward g.u g.e.ℓ c x)) (𝓝 x) := by
  simpa only [h.center] using h.graph_smooth.continuousAt.tendsto

/-- Uniqueness of any continuous section through the central point. -/
theorem unique {ψ : Scalar}
    (hs : ContinuousAt ψ (forward g.u g.e.ℓ c x))
    (hb : ψ (forward g.u g.e.ℓ c x) = label x)
    (hc : ∀ᶠ z in 𝓝 (forward g.u g.e.ℓ c x),
       g.e.ℓ (g.u (z + (ψ z - label z) • db)) = label z + c) :
    ψ =ᶠ[𝓝 (forward g.u g.e.ℓ c x)] g.Φ := by
  let k : Chart := ⟨g.u,ψ,g.e⟩
  have ht : ContinuousAt k.graph (forward g.u g.e.ℓ c x) :=
    continuousAt_id.add ((hs.sub label.continuous.continuousAt).smul continuousAt_const)
  have ha : k.graph (forward g.u g.e.ℓ c x) = x := by
    change forward g.u g.e.ℓ c x + (ψ (forward g.u g.e.ℓ c x) -
      label (forward g.u g.e.ℓ c x)) • db = x
    rw [hb,forward_label,forward,add_assoc,← add_smul,sub_add_sub_cancel,
      sub_self,zero_smul,add_zero]
  have hk : Tendsto k.graph (𝓝 (forward g.u g.e.ℓ c x)) (𝓝 x) := by
    simpa only [ha] using ht.tendsto
  filter_upwards [hk.eventually h.left,hc] with z hz he
  have h₁ : forward g.u g.e.ℓ c (k.graph z) = z := by
    change g.e.ℓ (g.u (k.graph z)) = label z + c at he
    rw [forward,he,add_sub_cancel_right,k.graph_label]
    change z + (ψ z - label z) • db + (label z - ψ z) • db = z
    rw [add_assoc,← add_smul,sub_add_sub_cancel,sub_self,zero_smul,add_zero]
  rw [h₁] at hz
  exact (k.graph_label z).symm.trans ((congrArg label hz.symm).trans (g.graph_label z))

/-- Derivatives of the inverse obtained by differentiating the level
equation. This also computes the initial slopes without a prior chart. -/
theorem derivative (hu : DifferentiableAt ℝ g.u x)
    (hp : pressureX g.e.ℓ (jetAt g.u x) ≠ 0) (a : Point) :
    D a g.Φ (forward g.u g.e.ℓ c x) = label a +
      (label a - g.e.ℓ (D a g.u x)) / pressureX g.e.ℓ (jetAt g.u x) := by
  let z := forward g.u g.e.ℓ c x
  have hc : DifferentiableAt ℝ g.u (g.graph z) := h.center.symm ▸ hu
  have hs : DifferentiableAt ℝ g.U z :=
    hc.comp z (h.graph_smooth.differentiableAt (by decide))
  have hd := ((HasD.eval hs a).linear g.e.ℓ).congr (g := fun y => label y + c) h.coordinate
  have he := hd.value
  rw [D,fderiv_add_const,label.fderiv,U_D (h.smooth.differentiableAt (by decide)) hc,
    h.center,map_add,map_smul,smul_eq_mul] at he
  rw [← sub_eq_iff_eq_add',eq_div_iff hp]
  exact eq_sub_iff_add_eq'.mpr he.symm

theorem spacing (hu : DifferentiableAt ℝ g.u x)
    (hp : pressureX g.e.ℓ (jetAt g.u x) ≠ 0) :
    g.J (forward g.u g.e.ℓ c x) = (pressureX g.e.ℓ (jetAt g.u x))⁻¹ := by
  rw [J,h.derivative hu hp,label_b,show g.e.ℓ (D db g.u x) = pressureX g.e.ℓ (jetAt g.u x) from rfl,
    sub_div,div_self hp,one_div]
  ring

theorem slope (hu : DifferentiableAt ℝ g.u x)
    (hp : pressureX g.e.ℓ (jetAt g.u x) ≠ 0) (i : Axis) :
    g.K i (forward g.u g.e.ℓ c x) = tilt g.e.ℓ (jetAt g.u x) i := by
  rw [K,h.derivative hu hp,label_y,zero_add,zero_sub]
  rfl

theorem speed (hu : DifferentiableAt ℝ g.u x)
    (hp : pressureX g.e.ℓ (jetAt g.u x) ≠ 0) :
    D dt g.Φ (forward g.u g.e.ℓ c x) =
      -g.e.ℓ (D dt g.u x) / pressureX g.e.ℓ (jetAt g.u x) := by
  rw [h.derivative hu hp,label_t,zero_add,zero_sub]

theorem args_eq (hu : DifferentiableAt ℝ g.u x)
    (hp : pressureX g.e.ℓ (jetAt g.u x) ≠ 0) :
    g.args (forward g.u g.e.ℓ c x) = input g.e.ℓ (jetAt g.u x) :=
  Prod.ext h.state (funext (h.slope hu hp))

/-- The inverse satisfies the assumptions of the pressure equations
as soon as the eigenpair is regular at the computed Cartesian input. -/
theorem valid (hu : ContDiffAt ℝ 2 g.u x) (hs : ∀ᶠ p in 𝓝 x, SolvesAt g.u p)
    (hp : 0 < pressureX g.e.ℓ (jetAt g.u x))
    (he : g.e.Regular (input g.e.ℓ (jetAt g.u x))) :
    g.Valid (forward g.u g.e.ℓ c x) := by
  refine ⟨by rwa [h.center],by rwa [h.center],h.smooth,?_,⟨c,h.coordinate⟩,?_⟩
  · rw [h.spacing (hu.differentiableAt (by decide)) hp.ne']
    exact inv_pos.mpr hp
  · rwa [h.args_eq (hu.differentiableAt (by decide)) hp.ne']

end InverseAt

theorem Valid.nearby {z : Point} (h : g.Valid z)
    (he : ∀ᶠ w in 𝓝 (g.args z), g.e.Regular w) :
    ∀ᶠ z' in 𝓝 z, g.Valid z' := by
  have ht := h.graph_smooth.continuousAt.tendsto
  obtain ⟨c,hc⟩ := h.coordinate
  filter_upwards [ht.eventually (h.solution.eventually (by simp)),
    ht.eventually (eventually_eventually_nhds.mpr h.physical), h.graph.eventually (by simp),
    h.J_positive,eventually_eventually_nhds.mpr hc,
    (h.args_D db).diff.continuousAt.tendsto.eventually he] with w hu hs hΦ hj hc' he'
  exact ⟨hu,hs,hΦ,hj,⟨c,hc'⟩,he'⟩

/-- A genuine local pressure chart. It is a two-sided inverse and the
pressure equations apply on an open neighborhood in all four variables. -/
structure Patch (g : Chart) (c : ℝ) (x : Point) : Prop extends InverseAt g c x where
  regular : ∀ᶠ z in 𝓝 (forward g.u g.e.ℓ c x), g.Valid z

namespace Patch

theorem valid (h : g.Patch c x) : g.Valid (forward g.u g.e.ℓ c x) :=
  h.regular.self_of_nhds

theorem equations (h : g.Patch c x) :
    ∀ᶠ z in 𝓝 (forward g.u g.e.ℓ c x),
      Equations (g.frame z) (D dt g.Φ z) (g.jet dt z) (g.jet db z) (g.side z) :=
  h.regular.mono fun _ hv => hv.equations

theorem principal (h : g.Patch c x) :
    ∀ᶠ z in 𝓝 (forward g.u g.e.ℓ c x),
      Principal (g.frame z) (g.jet dt z) (g.jet db z) (g.side z) :=
  h.regular.mono fun _ hv => hv.principal

theorem forward_smooth (h : g.Patch c x) :
    ContDiffAt ℝ 2 (forward g.u g.e.ℓ c) x := by
  have hu := h.valid.solution
  rw [h.center] at hu
  exact PressureRows.forward_smooth hu _ _

/-- The same graph works for nearby Cartesian points. -/
theorem nearby (h : g.Patch c x) : ∀ᶠ p in 𝓝 x, g.Patch c p := by
  have ht := h.forward_smooth.continuousAt.tendsto
  filter_upwards [ht.eventually (h.smooth.eventually (by simp)),
    eventually_eventually_nhds.mpr h.left,ht.eventually (eventually_eventually_nhds.mpr h.right),
    ht.eventually (eventually_eventually_nhds.mpr h.regular)] with p hp hl hr hv
  exact ⟨⟨hp,hl,hr⟩,hv⟩

end Patch

/-- Build the chart using the germ of a normalized tilted branch.
The slope test is entirely in terms of the Cartesian first derivatives. -/
theorem patch_of_smooth (e : Eigen) (c : ℝ) (hn : 2 ≤ n) (hu : ContDiffAt ℝ n u x)
    (hs : ∀ᶠ p in 𝓝 x, SolvesAt u p) (hp : 0 < pressureX e.ℓ (jetAt u x))
    (he : ∀ᶠ w in 𝓝 (input e.ℓ (jetAt u x)), e.Regular w) :
    ∃ Φ : Scalar, Patch ⟨u,Φ,e⟩ c x ∧ ContDiffAt ℝ n Φ (forward u e.ℓ c x) := by
  obtain ⟨Φ,hΦ,hreg⟩ := inverse_of_smooth e c hn hu hp.ne'
  have hv := hΦ.valid (hu.of_le hn) hs hp he.self_of_nhds
  refine ⟨Φ,⟨hΦ,hv.nearby ?_⟩,hreg⟩
  rw [hΦ.args_eq ((hu.of_le hn).differentiableAt (by decide)) hp.ne']
  exact he

theorem patch (e : Eigen) (c : ℝ) (hu : ContDiffAt ℝ 2 u x)
    (hs : ∀ᶠ p in 𝓝 x, SolvesAt u p) (hp : 0 < pressureX e.ℓ (jetAt u x))
    (he : ∀ᶠ w in 𝓝 (input e.ℓ (jetAt u x)), e.Regular w) :
    ∃ Φ : Scalar, Patch ⟨u,Φ,e⟩ c x := by
  obtain ⟨Φ,hΦ,_⟩ := patch_of_smooth e c le_rfl hu hs hp he
  exact ⟨Φ,hΦ⟩

end Chart

/-- The test compares transverse pressure derivatives to the positive
longitudinal derivative. No bound on its reciprocal is imposed. -/
def admissible (ℓ : Row) (a : State) (r : ℝ) : Set CartesianJet :=
  {q | 0 < pressureX ℓ q ∧ dist q.1 a < r ∧ ‖pressureY ℓ q‖ < r * pressureX ℓ q}

theorem pressureX_continuous (ℓ : Row) : Continuous (pressureX ℓ) :=
  ℓ.continuous.comp (continuous_snd.clm_apply continuous_const)

theorem pressureY_continuous (ℓ : Row) : Continuous (pressureY ℓ) :=
  continuous_pi fun _ => ℓ.continuous.comp (continuous_snd.clm_apply continuous_const)

theorem tilt_continuous {q : CartesianJet} (hp : pressureX ℓ q ≠ 0) :
    ContinuousAt (tilt ℓ) q :=
  continuousAt_pi.mpr fun i =>
    ((continuous_apply i).comp (pressureY_continuous ℓ)).continuousAt.neg.div
      (pressureX_continuous ℓ).continuousAt hp

theorem input_continuous {q : CartesianJet} (hp : pressureX ℓ q ≠ 0) :
    ContinuousAt (input ℓ) q :=
  continuousAt_fst.prodMk_nhds (tilt_continuous hp)

theorem admissible_open (ℓ : Row) (a : State) (r : ℝ) : IsOpen (admissible ℓ a r) :=
  (isOpen_lt continuous_const (pressureX_continuous ℓ)).inter
    ((isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      (isOpen_lt (pressureY_continuous ℓ).norm (continuous_const.mul (pressureX_continuous ℓ))))

theorem admissible_iff {q : CartesianJet} {a : State} {r : ℝ} (hr : 0 < r) :
    q ∈ admissible ℓ a r ↔ 0 < pressureX ℓ q ∧ dist (input ℓ q) (a,0) < r := by
  rw [admissible,Set.mem_setOf_eq]
  refine and_congr_right fun hp => ?_
  rw [Prod.dist_eq,max_lt_iff]
  change dist q.1 a < r ∧ ‖pressureY ℓ q‖ < r * pressureX ℓ q ↔
    dist q.1 a < r ∧ dist (tilt ℓ q) 0 < r
  rw [dist_zero_right,pi_norm_lt_iff hr,pi_norm_lt_iff (mul_pos hr hp)]
  simp only [tilt,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hp,div_lt_iff₀ hp]

theorem plane_mem {q : CartesianJet} {r : ℝ} (hr : 0 < r)
    (hp : 0 < pressureX ℓ q) (hy : pressureY ℓ q = 0) :
    q ∈ admissible ℓ q.1 r :=
  ⟨hp,by rwa [dist_self],by rw [hy,norm_zero]; exact mul_pos hr hp⟩

namespace Eigen.Magnetosonic

variable {e : Eigen} {i : Family} {a : State} {d : ℝ} (h : e.Magnetosonic i a d)
include h

/-- The same signed eigenbranch works for all jets in this open set. -/
theorem radius :
    ∃ r > (0:ℝ), ∀ q ∈ admissible (Pressure.row d) a r,
      ∀ᶠ w in 𝓝 (input e.ℓ q), e.Regular w := by
  have hn : ∀ᶠ p in 𝓝 (a,(0:Slopes)), ∀ᶠ w in 𝓝 p, e.Regular w :=
    eventually_eventually_nhds.mpr (h.smooth.mono fun _ hw => hw.2.2.1)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨r,hr,?_⟩
  intro q hq
  rw [h.signed]
  exact hb ((admissible_iff hr).mp hq).2

theorem patches :
    ∃ r > (0:ℝ), ∀ (u : Field) (x : Point) (c : ℝ), ContDiffAt ℝ 2 u x →
      (∀ᶠ p in 𝓝 x, SolvesAt u p) → jetAt u x ∈ admissible (Pressure.row d) a r →
      ∃ Φ : Scalar, Chart.Patch ⟨u,Φ,e⟩ c x := by
  obtain ⟨r,hr,hb⟩ := h.radius
  refine ⟨r,hr,fun u x c hu hs hq => Chart.patch e c hu hs ?_ (hb _ hq)⟩
  rw [h.signed]
  exact hq.1

end Eigen.Magnetosonic

/-- At any oblique state construct the normalized branch and all nearby
C² charts. The center c may in particular be chosen to give label zero at x. -/
theorem local_pressure (i : Family) {a : State} (ha : a ∈ oblique) {d : ℝ} (hd : d ≠ 0) :
    ∃ e : Eigen, e.Magnetosonic i a d ∧ ∃ r > (0:ℝ),
      ∀ (u : Field) (x : Point) (c : ℝ), ContDiffAt ℝ 2 u x →
      (∀ᶠ p in 𝓝 x, SolvesAt u p) → jetAt u x ∈ admissible (Pressure.row d) a r →
      ∃ Φ : Scalar, Chart.Patch ⟨u,Φ,e⟩ c x := by
  obtain ⟨e,he⟩ := Eigen.magnetosonic i ha hd
  exact ⟨e,he,he.patches⟩

/-- A fixed C¹ neighborhood of a plane jet. Only the two transverse
derivatives of the pressure are required to vanish on the reference. -/
theorem near_plane (i : Family) {q : CartesianJet} (ha : q.1 ∈ oblique)
    {d : ℝ} (hd : d ≠ 0) (hp : 0 < pressureX (Pressure.row d) q)
    (hy : pressureY (Pressure.row d) q = 0) :
    ∃ e : Eigen, e.Magnetosonic i q.1 d ∧ ∃ δ > (0:ℝ),
      ∀ (u : Field) (x : Point) (c : ℝ), ContDiffAt ℝ 2 u x →
      (∀ᶠ p in 𝓝 x, SolvesAt u p) → dist (jetAt u x) q < δ →
      ∃ Φ : Scalar, Chart.Patch ⟨u,Φ,e⟩ c x := by
  obtain ⟨e,he,r,hr,hb⟩ := local_pressure i ha hd
  obtain ⟨δ,hδ,ht⟩ := Metric.isOpen_iff.mp (admissible_open _ _ _) q (plane_mem hr hp hy)
  exact ⟨e,he,δ,hδ,fun u x c hu hs hq => hb u x c hu hs (ht hq)⟩

/-! ## The entire frame at the anchor in Cartesian variables -/

/-- Only the tilt and the spacing have a denominator. Subtraction of
the singular line leaves the residual V in the original physical scale. -/
def atJet (e : Eigen) (q : CartesianJet) : Data :=
  ⟨q.1,(pressureX e.ℓ q)⁻¹,tilt e.ℓ q,
    q.2 db - pressureX e.ℓ q • e.vector (input e.ℓ q),
    fun i => q.2 (dy i) + tilt e.ℓ q i • q.2 db⟩

def shift (e : Eigen) (q : CartesianJet) : ℝ :=
  (atJet e q).J * (e.frame (atJet e q)).σ

namespace Chart.Patch

variable {g : Chart} (h : g.Patch c x)
include h

theorem smooth_at : ContDiffAt ℝ 2 g.u x := by
  simpa only [h.center] using h.valid.solution

theorem pressure_pos : 0 < pressureX g.e.ℓ (jetAt g.u x) := by
  have ht := (h.valid.gauge db).self_of_nhds
  rw [U_D (h.smooth.differentiableAt (by decide))
    (h.valid.solution.differentiableAt (by decide)),h.center,map_add,map_smul,
    smul_eq_mul,label_b] at ht
  have hj := h.valid.positive
  change 0 < g.e.ℓ (D db g.u x)
  apply pos_of_mul_pos_right _ hj.le
  have he : g.J (forward g.u g.e.ℓ c x) * g.e.ℓ (D db g.u x) = 1 := by
    rw [J]
    linarith only [ht]
  rw [he]
  exact zero_lt_one

theorem data_eq : g.data (forward g.u g.e.ℓ c x) = atJet g.e (jetAt g.u x) := by
  have hd := h.smooth_at.differentiableAt (by decide)
  have hp := h.pressure_pos.ne'
  have hv : g.V (forward g.u g.e.ℓ c x) = D db g.u x -
      pressureX g.e.ℓ (jetAt g.u x) • g.e.vector (input g.e.ℓ (jetAt g.u x)) := by
    rw [V,h.spacing hd hp,h.args_eq hd hp,inv_inv,
      U_D (h.smooth.differentiableAt (by decide))
        (h.valid.solution.differentiableAt (by decide)),h.center,label_b,
      show D db g.Φ (forward g.u g.e.ℓ c x) = _ from h.spacing hd hp,
      sub_smul,one_smul,add_sub_cancel,smul_sub,smul_inv_smul₀ hp]
  have hw i : g.W i (forward g.u g.e.ℓ c x) = D (dy i) g.u x +
      tilt g.e.ℓ (jetAt g.u x) i • D db g.u x := by
    rw [W,U_D (h.smooth.differentiableAt (by decide))
      (h.valid.solution.differentiableAt (by decide)),h.center,label_y,sub_zero,
      show D (dy i) g.Φ (forward g.u g.e.ℓ c x) = _ from h.slope hd hp i]
  rw [data,h.state,h.spacing hd hp,hv,funext (h.slope hd hp),funext hw]
  rfl

theorem shift_eq :
    g.J (forward g.u g.e.ℓ c x) * (g.frame (forward g.u g.e.ℓ c x)).σ =
      shift g.e (jetAt g.u x) := by
  rw [shift,← h.data_eq]
  rfl

end Chart.Patch

/-! ## A common branch and a common inverse bound -/

/-- The shift can be tested on the Cartesian jet, before solving for
any derivative in the label direction. -/
theorem shift_continuous {e : Eigen} {q : CartesianJet}
    (hu : q.1 ∈ Ω) (hp : pressureX e.ℓ q ≠ 0) (he : e.Regular (input e.ℓ q)) :
    ContinuousAt (shift e) q := by
  have hc := input_continuous hp
  have hx := (pressureX_continuous e.ℓ).continuousAt (x := q)
  have hd (a : Point) : ContinuousAt (fun v : CartesianJet => v.2 a) q :=
    (continuous_snd.clm_apply continuous_const).continuousAt
  have hv : ContinuousAt (fun v => (atJet e v).V) q :=
    (hd db).sub (hx.smul (he.vector.continuousAt.comp hc))
  have hw (i) : ContinuousAt (fun v => (atJet e v).W i) q :=
    (hd (dy i)).add (((continuousAt_pi.mp (tilt_continuous hp)) i).smul (hd db))
  have hm : ContinuousAt (fun v => (e.frame (atJet e v)).M) q :=
    (((pencil_smooth _ hu (tilt e.ℓ q)).continuousAt.comp (f := input e.ℓ) hc).sub
      ((he.speed.continuousAt.comp hc).smul continuousAt_const))
  have ht (i : Axis) : ContinuousAt (fun v : CartesianJet => transverse i v.1) q :=
    (symbol_smooth i.succ hu).continuousAt.comp continuousAt_fst
  have apply_at {f : CartesianJet → Mat} {v : CartesianJet → State}
      (hf : ContinuousAt f q) (hv : ContinuousAt v q) :
      ContinuousAt (fun p => f p (v p)) q := by
    have he : Continuous (fun w : Mat × State => w.1 w.2) := continuous_fst.clm_apply continuous_snd
    exact he.continuousAt.comp (hf.prodMk_nhds hv)
  have hs : ContinuousAt (fun v => (e.frame (atJet e v)).div (atJet e v).W) q :=
    by
      simp only [Frame.div,Fin.sum_univ_two]
      exact (apply_at (ht 0) (hw 0)).add (apply_at (ht 1) (hw 1))
  exact (hx.inv₀ hp).mul (e.ℓ.continuous.continuousAt.comp ((apply_at hm hv).add hs)).neg

/-- A fixed branch and gap for a whole neighborhood of the flat input.
These constants are chosen before the nearby solution. -/
structure Selection (i : Family) (a : State) (d : ℝ) where
  e : Eigen
  branch : e.Magnetosonic i a d
  r : ℝ
  radius : 0 < r
  δ : ℝ
  positive : 0 < δ
  domain : ∀ w, dist w (a,(0:Slopes)) < r → w.1 ∈ Ω ∧ e.Regular w
  flat : ∀ v, dist v a < r →
    e.speed (v,0) = eigenvalue i v ∧ e.vector (v,0) = Pressure.normalized i v (Pressure.row d)
  lower : ∀ q : Data, dist (q.U,q.K) (a,(0:Slopes)) < r → |q.J * (e.frame q).σ| ≤ δ/2 →
    ∃ gap : Cusp.Normal.Gap (e.frame q).coeff, gap.δ = δ

theorem selection (i : Family) {a : State} (ha : a ∈ oblique) {d : ℝ} (hd : d ≠ 0) :
    Nonempty (Selection i a d) := by
  obtain ⟨e,he⟩ := Eigen.magnetosonic i ha hd
  obtain ⟨δ,hδ,hl⟩ := he.gap ha
  have ho : ∀ᶠ w in 𝓝 (a,(0:Slopes)), w.1 ∈ Ω :=
    (continuous_fst.tendsto _).eventually (domain_open.mem_nhds ha.1)
  have hf := (continuous_fst.tendsto (a,(0:Slopes))).eventually he.flat
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (ho.and (he.smooth.and (hf.and hl)))
  refine ⟨⟨e,he,r,hr,δ,hδ,fun w hw => ⟨(hb hw).1,(hb hw).2.1.2.2.1⟩,?_,?_⟩⟩
  · intro v hv
    have hw : dist (v,(0:Slopes)) (a,0) < r := by simp [Prod.dist_eq,max_lt_iff,hv,hr]
    exact (hb hw).2.2.1
  · intro q hq hs
    exact (hb hq).2.2.2 q rfl hs

/-- The graph equations and the projected inverse coexist on an open
neighborhood. The lower bound is the same δ at all its points. -/
structure Chart.WithGap (g : Chart) (c : ℝ) (x : Point) (δ : ℝ) : Prop extends g.Patch c x where
  invertible : ∀ᶠ z in 𝓝 (forward g.u g.e.ℓ c x),
    ∃ gap : Cusp.Normal.Gap (g.frame z).coeff, gap.δ = δ

namespace Selection
variable {i : Family} {a : State} {d : ℝ} (s : Selection i a d)

def accepted : Set CartesianJet :=
  {q | q ∈ admissible s.e.ℓ a s.r ∧ |shift s.e q| < s.δ/2}

theorem interior {q : CartesianJet} (hq : q ∈ s.accepted) :
    dist (input s.e.ℓ q) (a,0) < s.r :=
  ((admissible_iff s.radius).mp hq.1).2

theorem opened : IsOpen s.accepted := by
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have he := s.domain _ (s.interior hq)
  have hs := shift_continuous he.1 hq.1.1.ne' he.2
  exact Filter.inter_mem ((admissible_open _ _ _).mem_nhds hq.1)
    (hs.abs.eventually (gt_mem_nhds hq.2))

theorem section_exists (c : ℝ) (hu : ContDiffAt ℝ 2 u x)
    (hs : ∀ᶠ p in 𝓝 x, SolvesAt u p) (hq : jetAt u x ∈ s.accepted) :
    ∃ Φ : Scalar, Chart.WithGap ⟨u,Φ,s.e⟩ c x s.δ := by
  have he : ∀ᶠ w in 𝓝 (input s.e.ℓ (jetAt u x)), s.e.Regular w :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (s.interior hq)))
      fun w hw => (s.domain w hw).2
  obtain ⟨Φ,hΦ⟩ := Chart.patch s.e c hu hs hq.1.1 he
  let g : Chart := ⟨u,Φ,s.e⟩
  have hv : g.Valid (forward u s.e.ℓ c x) := hΦ.valid
  have hb : ∀ᶠ w in 𝓝 (g.args (forward u s.e.ℓ c x)), dist w (a,(0:Slopes)) < s.r := by
    rw [hΦ.args_eq (hu.differentiableAt (by decide)) hq.1.1.ne']
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (s.interior hq))
  have ht : ∀ᶠ z in 𝓝 (forward u s.e.ℓ c x), |g.J z * (g.frame z).σ| < s.δ/2 := by
    have h₀ : |g.J (forward u s.e.ℓ c x) * (g.frame (forward u s.e.ℓ c x)).σ| < s.δ/2 :=
      (congrArg abs hΦ.shift_eq).trans_lt hq.2
    exact ((hv.J_D db).diff.continuousAt.mul (hv.σ_D db).diff.continuousAt).abs.eventually
      (gt_mem_nhds h₀)
  refine ⟨Φ,hΦ,?_⟩
  filter_upwards [(hv.args_D db).diff.continuousAt.tendsto.eventually hb,ht] with z hz hj
  exact s.lower (g.data z) hz hj.le

end Selection
end MHDFourCusp.MHD.PressureRows
