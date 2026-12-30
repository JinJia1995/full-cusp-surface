import MHDFourCusp.EntryData
import MHDFourCusp.BootstrapOpen

/-!
# Bounds on the initial time interval

Use the compact backward cone of each event. The constants depend on the
fixed upper time τ, the physical state set and the order of differentiation.
-/

set_option autoImplicit false
namespace MHDFourCusp.Entry
open Filter Set Topology Wall MHD
open PlaneFlow (Below)
open PlaneRays (Background α X event Y)
open scoped ContDiff
noncomputable section

structure Window (T : ℝ → ℝ) (K : Set State) (U : Wall.Field State) (b : ℝ)
    (N : ℕ) (τ M C ε : ℝ) : Prop where
  bg : Background T U b K
  data : Datum T U ε
  init : Initial N M
  costs : Costs K N C
  time : 0 < τ
  pos : 0 < ε
  small : ε ≤ 1
  unit : 2*M*ε ≤ 1
  gain : C*(2*M)^2*τ*ε < M

variable {T : ℝ → ℝ} {K : Set State} {U : Wall.Field State}
  {b τ M C ε : ℝ} {N : ℕ} {p : Point}

namespace Window
variable (h : Window T K U b N τ M C ε)
include h

theorem integrate (hp : Below T p) (j : Family) (m : ℕ) {L : ℝ}
    (hb : ∀ s ∈ Ico 0 p.1,
      |D mhd j (spatial mhd j m) U (event U j p s)| ≤ L) :
    |spatial mhd j m U p - ε * Entry.init j m (ε,α U j p)| ≤ L * p.1 := by
  let f := fun s => spatial mhd j m U (event U j p s)
  let g := fun s => D mhd j (spatial mhd j m) U (event U j p s)
  have hd (s) (hs : s ∈ Icc 0 p.1) : HasDerivWithinAt f (g s) (Icc 0 p.1) s := by
    have hx := regular h.bg (h.bg.event_below j hp hs)
    exact ((Smooth.atPoint (smooth_spatial mhd j m) hx).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (h.bg.ray_ode j hp hs))).hasDerivWithinAt
  have bnd (s) (hs : s ∈ Ico 0 p.1) : ‖g s‖ ≤ L := by rw [Real.norm_eq_abs]; exact hb s hs
  have e := norm_image_sub_le_of_norm_deriv_le_segment' hd bnd p.1 (right_mem_Icc.mpr hp.1)
  have start : event U j p 0 = (0,α U j p) :=
    Prod.ext rfl ((h.bg.velocity j).initial hp)
  unfold f at e
  rwa [Real.norm_eq_abs,sub_zero,h.bg.event_end j hp,start,h.data.spatial h.bg j m _ h.pos.le] at e

theorem all (hp : Below T p) (ht : p.1 ≤ τ) : All U N p (2*M*ε) := by
  let P := fun z => ∀ j : Family, ∀ m ≤ N, |spatial mhd j m U z| < 2*M*ε
  have below (z : Point) (hz : z ∈ Bootstrap.past 0 p) : Below T z :=
    hp.cone_subset h.bg.slope hz.1
  have hc (z) (hz : z ∈ Bootstrap.past 0 p) (good : P z) : ∀ᶠ y in 𝓝 z, P y := by
    apply eventually_all.mpr
    intro j
    apply (eventually_all_finite (finite_Iic N)).mpr
    intro m hm
    exact (smooth_spatial mhd j m (regular h.bg (below z hz))).continuousAt.abs.eventually_lt
      continuousAt_const (good j m hm)
  have step (z) (hz : z ∈ Bootstrap.past 0 p)
      (past : ∀ y ∈ Bootstrap.past 0 z, y.1 < z.1 → P y) : P z := by
    have bg := below z hz
    have hM := h.init.pos
    have hC := h.costs.pos
    have he := h.pos
    intro j m hm
    have bnd (s) (hs : s ∈ Ico 0 z.1) :
        |D mhd j (spatial mhd j m) U (event U j z s)| ≤ C*(2*M*ε)^2 := by
      have hy := h.bg.event_below j bg (Ico_subset_Icc_self hs)
      have good := past (event U j z s)
        ⟨h.bg.event_cone j bg (Ico_subset_Icc_self hs),hs.1⟩ hs.2
      exact h.costs.source _ _ (regular h.bg hy) (h.bg.states _ hy) _ (by positivity) h.unit
        (fun i k hk => (good i k hk).le) j m hm
    have start : |ε * Entry.init j m (ε,α U j z)| ≤ ε*M := by
      rw [abs_mul,abs_of_pos he]
      exact mul_le_mul_of_nonneg_left (h.init.wave j m hm _ ε ⟨he.le,h.small⟩) he.le
    have bound := h.integrate bg j m bnd
    have tri := abs_sub_le (spatial mhd j m U z) (ε * Entry.init j m (ε,α U j z)) 0
    rw [sub_zero,sub_zero] at tri
    have len := hz.1.1.2.trans ht
    have l := mul_le_mul_of_nonneg_left len (show 0 ≤ C*(2*M*ε)^2 by positivity)
    linarith only [tri,bound,start,l,mul_lt_mul_of_pos_right h.gain he]
  exact fun j m hm => (Bootstrap.cone_induction le_rfl hp.1 P hc step j m hm).le

theorem rpos : 0 ≤ 2*M*ε := mul_nonneg (mul_nonneg (by norm_num) h.init.pos.le) h.pos.le

theorem wave (hp : Below T p) (ht : p.1 ≤ τ) (j : Family) :
    |w mhd j U p - ε * deriv (projected j) (α U j p)| ≤ (C*(2*M)^2*τ + M) * ε^2 := by
  have hC := h.costs.pos
  have he := h.pos
  have hb (s) (hs : s ∈ Ico 0 p.1) :
      |D mhd j (spatial mhd j 0) U (event U j p s)| ≤ C*(2*M*ε)^2 := by
    have hy := h.bg.event_below j hp (Ico_subset_Icc_self hs)
    exact h.costs.source _ _ (regular h.bg hy) (h.bg.states _ hy) _ h.rpos h.unit
      (h.all hy (hs.2.le.trans ht)) j 0 (Nat.zero_le _)
  have h₁ := h.integrate hp j 0 hb
  have h₂ := h.init.error j (α U j p) ε ⟨he.le,h.small⟩
  refine (abs_sub_le _ (ε * Entry.init j 0 (ε,α U j p)) _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos he]
  exact (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (mul_le_mul_of_nonneg_left h₂ he.le)).trans_eq (by ring)

theorem spacing (hp : Below T p) (ht : p.1 ≤ τ) (i : Family) :
    |Bootstrap.J (X U) (α U) i p - 1| ≤ (4*C*M*τ)*ε := by
  have hM := h.init.pos
  have hC := h.costs.pos
  have he := h.pos
  let f := fun s => PlaneFlow.dx (PlaneRays.speed U i) (s,Y U i p s)
  have hb (s) (hs : s ∈ uIoc 0 p.1) : ‖f s‖ ≤ C*(2*M*ε) := by
    rw [uIoc_of_le hp.1] at hs
    have hy := h.bg.event_below i hp (Ioc_subset_Icc_self hs)
    rw [Real.norm_eq_abs]
    exact h.costs.speed _ _ (regular h.bg hy) (h.bg.states _ hy) _ h.rpos h.unit
      (h.all hy (hs.2.trans ht)) i
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hp.1] at hi
  have hτ := hi.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  have hu : C*(2*M*ε)*τ ≤ 1 := by
    apply le_of_mul_le_mul_right _ hM
    linarith only [h.gain,hM]
  change |Interaction.spacing (X U i) (p.1,α U i p) - 1| ≤ _
  rw [h.bg.jacobian i hp]
  exact (Real.abs_exp_sub_one_le (hτ.trans hu)).trans
    ((mul_le_mul_of_nonneg_left hτ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem amplitude (hp : Below T p) (ht : p.1 ≤ τ) (i : Family) :
    |Bootstrap.amp U (X U) (α U) i p - ε * deriv (projected i) (α U i p)| ≤
      ((4*C*M*τ)*(2*M) + C*(2*M)^2*τ + M) * ε^2 := by
  have hw : |w mhd i U p| ≤ 2*M*ε := h.all hp ht i 0 (Nat.zero_le _)
  have hx : Interaction.graph (X U i) (Bootstrap.q (α U) i p) = p := h.bg.event_end i hp
  rw [Bootstrap.amp,PlaneEquations.amplitude,hx]
  change |Bootstrap.J (X U) (α U) i p * w mhd i U p - _| ≤ _
  refine (abs_sub_le _ (w mhd i U p) _).trans ?_
  rw [← sub_one_mul,abs_mul]
  exact (add_le_add (mul_le_mul (h.spacing hp ht i) hw (abs_nonneg _)
    ((abs_nonneg _).trans (h.spacing hp ht i))) (h.wave hp ht i)).trans_eq (by ring)

theorem state {G : ℝ} (co : StrongEstimate.Coeff K G) (hp : Below T p) (ht : p.1 ≤ τ) :
    ‖U p-rest‖ ≤ (StrongEstimate.total G*(2*M)*τ + M) * ε := by
  let j := Family.leftFast
  let f := U ∘ event U j p
  let g := fun s => fderiv ℝ U (event U j p s) (1,PlaneRays.along U j p j s)
  have hd (s) (hs : s ∈ Icc 0 p.1) : HasDerivWithinAt f (g s) (Icc 0 p.1) s :=
    ((h.bg.physical _ (h.bg.event_below j hp hs)).diff.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (h.bg.ray_ode j hp hs))).hasDerivWithinAt
  have hb (s) (hs : s ∈ Icc 0 p.1) : ‖g s‖ ≤ StrongEstimate.total G * (2*M*ε) := by
    have hy := h.bg.event_below j hp hs
    have bound := StrongEstimate.sum_bound
      (r := fun i => StrongEstimate.factor j i (U (event U j p s)))
      (w := fun i => w mhd i U (event U j p s))
      (co.state _ (h.bg.states _ hy) j) (fun i => h.all hy (hs.2.trans ht) i 0 (Nat.zero_le N))
    rw [show g s = _ from state_diff (regular h.bg hy) (1,PlaneRays.along U j p j s)]
    simp only [one_mul,smul_smul,StrongEstimate.factor] at bound ⊢
    exact bound
  have hh := (convex_Icc 0 p.1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr hp.1) (right_mem_Icc.mpr hp.1)
  have start : event U j p 0 = (0,α U j p) :=
    Prod.ext rfl ((h.bg.velocity j).initial hp)
  simp only [f,Function.comp_apply,h.bg.event_end j hp,start,h.data.initial,
    Real.norm_eq_abs,sub_zero,abs_of_nonneg hp.1] at hh
  have he := h.pos
  have hi : ‖MHD.data ε (α U j p) - rest‖ ≤ ε*M := by
    rw [MHD.data,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left (h.init.state _) he.le
  refine (norm_sub_le_norm_sub_add_norm_sub _ (MHD.data ε (α U j p)) _).trans ?_
  exact (add_le_add (hh.trans (mul_le_mul_of_nonneg_left ht
    (mul_nonneg co.total_nonneg h.rpos))) hi).trans_eq (by ring)

end Window

end
end MHDFourCusp.Entry

