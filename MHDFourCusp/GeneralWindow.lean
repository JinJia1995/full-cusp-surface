import MHDFourCusp.GeneralInitialStart
import MHDFourCusp.EntryGain

/-!
# Actual nonlinear waves on a fixed time interval

This version of the backward cone argument from EntryWindow starts
at the jets of an arbitrary compactly supported plane profile, keeps
the true spatial jet at the foot of the ray and compares every order
to its frozen leading term.
-/

set_option autoImplicit false
set_option maxHeartbeats 510000
namespace MHDFourCusp.MHD.General
open Filter Set Topology Wall
open Entry (Costs All regular)
open PlaneFlow (Below)
open PlaneRays (Background α X event Y)
open scoped ContDiff
noncomputable section

/-- All bounds below come from `windows` for each physical profile.
The same constants work before the upper graph and solution are fixed. -/
structure Window (T : ℝ → ℝ) (K : Set State) (U : Wall.Field State) (b : ℝ)
    (φ : ℝ → State) (R : ℝ) (N : ℕ) (τ M C ε : ℝ) : Prop where
  bg : Background T U b K
  bound : 0 < M
  init : ∀ x, ‖U (0,x) - background b‖ ≤ M*ε
  jets : ∀ i m, m ≤ N → ∀ x,
    let a := iteratedDeriv m (deriv (projection b φ i)) x
    let a₂ := iteratedDeriv m (initialShift b φ i) x
    let S := spatial mhd i m U (0,x)
    |a| ≤ M ∧ |S| ≤ M*ε ∧ |S-ε*a| ≤ M*ε^2 ∧ |S-ε*a-ε^2*a₂| ≤ M*ε^3 ∧
      (R < |x| → S = 0)
  costs : Costs K N C
  time : 0 < τ
  pos : 0 < ε
  small : ε ≤ 1
  unit : 2*M*ε ≤ 1
  gain : C*(2*M)^2*τ*ε < M

variable {T : ℝ → ℝ} {K : Set State} {U : Wall.Field State}
  {b τ M C ε R : ℝ} {φ : ℝ → State} {N : ℕ} {p : Point}

theorem windows {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {b : A → ℝ} {φ : A → ℝ → State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, R < |x| → φ p x = 0) (N : ℕ)
    (hk : IsCompact K) (ho : K ⊆ oblique) (ht : 0 < τ) :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Background T U (b p) K → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
        Window T K U (b p) (φ p) R N τ M C ε := by
  obtain ⟨M,hm,hj⟩ := initial_start hb hc h hf hs N
  obtain ⟨C,hc'⟩ := Entry.costs N hk ho
  refine ⟨M,C,hm,hc'.pos,?_⟩
  have hu : ∀ᶠ ε in 𝓝 (0:ℝ), 2*M*ε < 1 :=
    ((continuous_const.mul continuous_id).continuousAt).eventually_lt
      continuousAt_const (by simp)
  have hv : ∀ᶠ ε in 𝓝 (0:ℝ), C*(2*M)^2*τ*ε < M :=
    ((continuous_const.mul continuous_id).continuousAt).eventually_lt
      continuousAt_const (by simpa using hm)
  filter_upwards [hj,Ioo_mem_nhdsGT zero_lt_one,eventually_nhdsWithin_of_eventually_nhds hu,
    eventually_nhdsWithin_of_eventually_nhds hv] with ε hw he hu' hv' p T U bg hp h₀
  obtain ⟨hi,hj'⟩ := hw p T U K bg hp h₀
  exact ⟨bg,hm,hi,hj',hc',ht,he.1,he.2.le,hu'.le,hv'⟩

namespace Window
variable (h : Window T K U b φ R N τ M C ε)
include h

theorem integrate (hp : Below T p) (j : Family) (m : ℕ) {L : ℝ}
    (hb : ∀ s ∈ Ico 0 p.1,
      |D mhd j (spatial mhd j m) U (event U j p s)| ≤ L) :
    |spatial mhd j m U p - spatial mhd j m U (0,α U j p)| ≤ L * p.1 := by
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
  rwa [Real.norm_eq_abs,sub_zero,h.bg.event_end j hp,start] at e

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
    have hM := h.bound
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
    have start : |spatial mhd j m U (0,α U j z)| ≤ M*ε := (h.jets j m hm _).2.1
    have bound := h.integrate bg j m bnd
    have tri := abs_sub_le (spatial mhd j m U z) (spatial mhd j m U (0,α U j z)) 0
    rw [sub_zero,sub_zero] at tri
    have len := hz.1.1.2.trans ht
    have l := mul_le_mul_of_nonneg_left len (show 0 ≤ C*(2*M*ε)^2 by positivity)
    linarith only [tri,bound,start,l,mul_lt_mul_of_pos_right h.gain he]
  exact fun j m hm => (Bootstrap.cone_induction le_rfl hp.1 P hc step j m hm).le

theorem rpos : 0 ≤ 2*M*ε := mul_nonneg (mul_nonneg (by norm_num) h.bound.le) h.pos.le

theorem wave (hp : Below T p) (ht : p.1 ≤ τ) (j : Family) (m : ℕ) (hm : m ≤ N) :
    |spatial mhd j m U p - ε * iteratedDeriv m (deriv (projection b φ j)) (α U j p)| ≤
      (C*(2*M)^2*τ + M) * ε^2 := by
  have hC := h.costs.pos
  have he := h.pos
  have hb (s) (hs : s ∈ Ico 0 p.1) :
      |D mhd j (spatial mhd j m) U (event U j p s)| ≤ C*(2*M*ε)^2 := by
    have hy := h.bg.event_below j hp (Ico_subset_Icc_self hs)
    exact h.costs.source _ _ (regular h.bg hy) (h.bg.states _ hy) _ h.rpos h.unit
      (h.all hy (hs.2.le.trans ht)) j m hm
  have h₁ := h.integrate hp j m hb
  have h₂ := (h.jets j m hm (α U j p)).2.2.1
  refine (abs_sub_le _ (spatial mhd j m U (0,α U j p)) _).trans ?_
  exact (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    h₂).trans_eq (by ring)

theorem spacing (hp : Below T p) (ht : p.1 ≤ τ) (i : Family) :
    |Bootstrap.J (X U) (α U) i p - 1| ≤ (4*C*M*τ)*ε := by
  have hM := h.bound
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
    |Bootstrap.amp U (X U) (α U) i p - ε * deriv (projection b φ i) (α U i p)| ≤
      ((4*C*M*τ)*(2*M) + C*(2*M)^2*τ + M) * ε^2 := by
  have hw : |Wall.w mhd i U p| ≤ 2*M*ε := h.all hp ht i 0 (Nat.zero_le _)
  have hx : Interaction.graph (X U i) (Bootstrap.q (α U) i p) = p := h.bg.event_end i hp
  rw [Bootstrap.amp,PlaneEquations.amplitude,hx]
  change |Bootstrap.J (X U) (α U) i p * Wall.w mhd i U p - _| ≤ _
  have hw' := h.wave hp ht i 0 (Nat.zero_le _)
  rw [iteratedDeriv_zero] at hw'
  refine (abs_sub_le _ (Wall.w mhd i U p) _).trans ?_
  rw [← sub_one_mul,abs_mul]
  exact (add_le_add (mul_le_mul (h.spacing hp ht i) hw (abs_nonneg _)
    ((abs_nonneg _).trans (h.spacing hp ht i))) hw').trans_eq (by ring)

theorem state {G : ℝ} (co : StrongEstimate.Coeff K G) (hp : Below T p) (ht : p.1 ≤ τ) :
    ‖U p-background b‖ ≤ (StrongEstimate.total G*(2*M)*τ + M) * ε := by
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
      (w := fun i => Wall.w mhd i U (event U j p s))
      (co.state _ (h.bg.states _ hy) j) (fun i => h.all hy (hs.2.trans ht) i 0 (Nat.zero_le N))
    rw [show g s = _ from state_diff (regular h.bg hy) (1,PlaneRays.along U j p j s)]
    simp only [one_mul,smul_smul,StrongEstimate.factor] at bound ⊢
    exact bound
  have hh := (convex_Icc 0 p.1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr hp.1) (right_mem_Icc.mpr hp.1)
  have start : event U j p 0 = (0,α U j p) :=
    Prod.ext rfl ((h.bg.velocity j).initial hp)
  simp only [f,Function.comp_apply,h.bg.event_end j hp,start,
    Real.norm_eq_abs,sub_zero,abs_of_nonneg hp.1] at hh
  have hi := h.init (α U j p)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (0,α U j p)) _).trans ?_
  exact (add_le_add (hh.trans (mul_le_mul_of_nonneg_left ht
    (mul_nonneg co.total_nonneg h.rpos))) hi).trans_eq (by ring)

end Window
end
end MHDFourCusp.MHD.General

#print axioms MHDFourCusp.MHD.General.windows
#print axioms MHDFourCusp.MHD.General.Window.wave
