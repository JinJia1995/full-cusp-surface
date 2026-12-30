import MHDFourCusp.CubicPosition
import MHDFourCusp.CoefficientSmooth
import MHDFourCusp.PlaneRate

/-!
# The endpoint and the physical rate for a magnetosonic family

All coefficients of the location formula are computed from the explicit
datum. The evolution inputs are the regular-side estimates and the
continuation criterion. We derive the spacing equation directly from
plane MHD. An extension of the physical solution at the first zero is
never used.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.PlaneEndpoint
open Set Filter Topology Interaction PlaneEquations Linearized Localization.Profile
noncomputable section

abbrev J (X : Scalar) := Function.curry (spacing X)
abbrev V (i : Family) (U : Field) (X : Scalar) := Function.curry (amplitude i U X)

def G (i : Family) (U : Field) (X : Scalar) (t a : ℝ) :=
  genuine i (pulled U X (t,a))

def A (i : Family) (U : Field) (X : Scalar) (t a : ℝ) :=
  ∑ j, speedDerivative i (pulled U X (t,a)) j * weak i U X j (t,a)

private theorem vertical_limit {E : Type*} [MetricSpace E] [CompleteSpace E]
    {L T a : ℝ} {f : Point → E} {I : Set ℝ} (ht : L < T) (ha : a ∈ I)
    (h : UniformContinuousOn f (Ico L T ×ˢ I)) :
    ∃ z, Tendsto (fun t => f (t,a)) (𝓝[<] T) (𝓝 z) := by
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp h ε he
  have hs : Tendsto (fun t => (t,a)) (𝓝[<] T) (𝓝 (T,a)) :=
    (show Tendsto id (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have hi := inter_mem (Ioo_mem_nhdsLT ht) (Metric.tendsto_nhds.mp hs _ (half_pos hd))
  refine ⟨_,image_mem_map hi,?_⟩
  rintro _ ⟨s,⟨hs₁,hs₂⟩,rfl⟩ _ ⟨t,⟨ht₁,ht₂⟩,rfl⟩
  refine hu (s,a) ⟨Ioo_subset_Ico_self hs₁,ha⟩ (t,a) ⟨Ioo_subset_Ico_self ht₁,ha⟩ ?_
  exact (dist_triangle_right _ _ (T,a)).trans_lt
    ((add_lt_add hs₂ ht₂).trans_eq (add_halves _))

/-- The Cauchy datum fixes the functions P, B, Q of timingData. On the
terminal strip we need the remainder estimates, the bounds on the jets
used for extension, and a closed admissible set for the states. -/
structure Regular (i : Family) (b D δ r ε T : ℝ) (K : Set State) (S : Set ℝ)
    (R : Set Point) (U : Field) (X : Scalar) : Prop where
  start : (timingData i).time ε - δ < T
  cap : T ≤ (timingData i).time ε + δ
  times : ∀ q ∈ R, q.1 ∈ Ico ((timingData i).time ε - δ) T
  labels : ∀ q ∈ R, q.2 ∈ S
  common : (timingData i).strip δ r ε T ⊆ R
  solution : ∀ q ∈ R, SolutionAt b U (graph X q)
  ray : ∀ q ∈ R, CharacteristicAt i U X q
  positive : ∀ q ∈ R, 0 < spacing X q
  position : ∀ q ∈ R, (timingData i).Position D ε q.1 q.2 (X q)
  spacing_bound : ∀ q ∈ R, (timingData i).Spacing D ε q.1 q.2 (spacing X q)
  continuation : ∀ c : ℝ, 0 < c → (∀ q ∈ R, c ≤ spacing X q) → (timingData i).time ε + δ ≤ T
  first : ∀ q ∈ (timingData i).strip δ r ε T,
    (timingData i).First D ε q.1 q.2 (deriv (J X q.1) q.2)
  second : ∀ q ∈ (timingData i).strip δ r ε T,
    (timingData i).Second D ε q.1 q.2 (deriv (deriv (J X q.1)) q.2)
  rate : ∀ q ∈ (timingData i).strip δ r ε T,
    (timingData i).TimeRate D ε q.2 (fderiv ℝ (spacing X) q (1,0))
  wave : ∀ q ∈ (timingData i).strip δ r ε T,
    |amplitude i U X q - ε * deriv (projected i) q.2| ≤ D*ε^2
  Jbound : Bounded ((timingData i).strip δ r ε T) (J X)
  firstBound : Bounded ((timingData i).strip δ r ε T) (fun t => deriv (J X t))
  secondBound : Bounded ((timingData i).strip δ r ε T) (fun t => deriv (deriv (J X t)))
  Xbound : Bounded ((timingData i).strip δ r ε T) (Function.curry X)
  vbound : Bounded ((timingData i).strip δ r ε T) (V i U X)
  closed : IsClosed K
  admissible : K ⊆ oblique
  states : ∀ q ∈ (timingData i).strip δ r ε T, pulled U X q ∈ K
  state_uniform : UniformContinuousOn (pulled U X) ((timingData i).strip δ r ε T)
  weak_uniform : ∀ j, UniformContinuousOn (weak i U X j) ((timingData i).strip δ r ε T)

variable {i : Family} {b D δ r ε T a : ℝ} {K : Set State} {S : Set ℝ} {R : Set Point}
  {U : Field} {X : Scalar}

namespace Regular

variable (h : Regular i b D δ r ε T K S R U X)
include h

theorem trace (ha : a ∈ Ioo ((timingData i).a₀-r) ((timingData i).a₀+r)) :
    ∃ z ∈ oblique, ∃ w : Family → ℝ,
      Tendsto (fun t => pulled U X (t,a)) (𝓝[<] T) (𝓝 z) ∧
      (∀ j, Tendsto (fun t => weak i U X j (t,a)) (𝓝[<] T) (𝓝 (w j))) ∧
      Tendsto (fun t => G i U X t a) (𝓝[<] T) (𝓝 (genuine i z)) ∧
      Tendsto (fun t => A i U X t a) (𝓝[<] T)
        (𝓝 (∑ j, speedDerivative i z j * w j)) := by
  have ha' := Ioo_subset_Icc_self ha
  obtain ⟨z,hz⟩ := vertical_limit h.start ha' h.state_uniform
  have hw (j) := vertical_limit h.start ha' (h.weak_uniform j)
  choose w hw using hw
  have hd : z ∈ oblique := by
    apply h.admissible
    refine h.closed.mem_of_tendsto hz ?_
    filter_upwards [Ioo_mem_nhdsLT h.start] with t ht
    exact h.states (t,a) ⟨Ioo_subset_Ico_self ht,ha'⟩
  refine ⟨z,hd,w,hz,hw,(speedDerivative_smooth i i hd).continuousAt.tendsto.comp hz,?_⟩
  exact tendsto_finset_sum Finset.univ fun j _ =>
    ((speedDerivative_smooth i j hd).continuousAt.tendsto.comp hz).mul (hw j)

theorem regular_side :
    (timingData i).OpenRegion S D δ r (genuine i rest) ε T R
      (J X) (Function.curry X) (V i U X) (G i U X) (A i U X) := by
  refine ⟨h.start,h.cap,h.times,h.labels,h.common,h.positive,h.spacing_bound,h.position,
    h.continuation,?_,h.Jbound,h.firstBound,h.secondBound,h.Xbound,h.vbound,?_,?_,?_⟩
  · intro t ht x hx
    have hp : (t,x) ∈ (timingData i).strip δ r ε T :=
      ⟨Ioo_subset_Ico_self ht,Ioo_subset_Icc_self hx⟩
    have hc := h.ray _ (h.common hp)
    have hu := h.solution _ (h.common hp)
    have hj : HasDerivAt (fun s => J X s x) (fderiv ℝ (spacing X) (t,x) (1,0)) t :=
      (spacing_differentiable hc.smooth).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    refine ⟨h.first _ hp,h.second _ hp,?_,?_,?_⟩
    · rw [hj.deriv]
      exact h.rate _ hp
    · unfold Wave
      rw [timingData_P,mul_div_cancel_left₀ _ (genuine_ne i rest_oblique)]
      exact h.wave _ hp
    · rw [hc.spacing_eq hu] at hj
      exact hj
  · intro t ht x hx
    have hc := h.ray (t,x) (h.common ⟨Ioo_subset_Ico_self ht,Ioo_subset_Icc_self hx⟩)
    exact hc.diff.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  · intro x hx
    obtain ⟨_,_,_,_,_,hg,_⟩ := h.trace hx
    exact hg.cauchy_map
  · intro x hx
    obtain ⟨_,_,_,_,_,_,ha⟩ := h.trace hx
    exact ha.cauchy_map

/-- Identification of the actual limiting coefficient. -/
theorem incoming {J' X' v' G' A' : FirstContact.Scalar} {C : ℝ}
    (hp : PastEq T (J X) (Function.curry X) (V i U X) (G i U X) (A i U X) J' X' v' G' A')
    (hr : (timingData i).JetRegion S D δ r (genuine i rest) ε T R J' X' v' G' A')
    (hc : (timingData i).Cusp δ r (genuine i rest) ε T C J' X' v' G' a) :
    ∃ z w, G' T a = genuine i z ∧ PlaneRate.Incoming i U X b a T z (v' T a) w := by
  obtain ⟨z,hd,w,hz,hw,hg,_⟩ := h.trace hc.interior
  have hi := Ioo_mem_nhdsLT h.start
  have ha := Ioo_subset_Icc_self hc.interior
  have hj : Tendsto (fun t => J' t a) (𝓝[<] T) (𝓝 (J' T a)) := by
    refine (hr.base.vertical ha _ (right_mem_Icc.mpr h.start.le)).mono_of_mem_nhdsWithin ?_
    exact Filter.mem_of_superset hi Ioo_subset_Icc_self
  rw [hc.zero] at hj
  refine ⟨z,w,tendsto_nhds_unique_of_eventuallyEq (hr.coef a hc.interior) hg ?_,
    hd,?_,hz,hj.congr' ?_,(hr.wave a hc.interior).congr' ?_,hw,hc.nonzero⟩
  · filter_upwards [hi] with t ht
    rw [hp.genuine t ht.2]
  · filter_upwards [hi] with t ht
    have hq := h.common (show (t,a) ∈ (timingData i).strip δ r ε T from
      ⟨Ioo_subset_Ico_self ht,ha⟩)
    exact ⟨h.ray _ hq,h.solution _ hq,h.positive _ hq⟩
  · filter_upwards [hi] with t ht
    rw [hp.spacing t ht.2]
    rfl
  · filter_upwards [hi] with t ht
    rw [hp.wave t ht.2]
    rfl

end Regular

/-- A C¹ extension need only agree locally along the incoming ray. -/
def Singular (U : Field) (X : Scalar) (a T x : ℝ) : Prop :=
  Tendsto (fun t => graph X (t,a)) (𝓝[<] T) (𝓝 (T,x)) ∧
  ¬ ∃ F : Field, ContDiffAt ℝ 1 F (T,x) ∧
    ∀ᶠ t in 𝓝[<] T, F =ᶠ[𝓝 (graph X (t,a))] U

theorem singular {J' X' v' G' A' : FirstContact.Scalar} {C : ℝ} {z : State} {w : Family → ℝ}
    (hp : PastEq T (J X) (Function.curry X) (V i U X) (G i U X) (A i U X) J' X' v' G' A')
    (hr : (timingData i).JetRegion S D δ r (genuine i rest) ε T R J' X' v' G' A')
    (hc : (timingData i).Cusp δ r (genuine i rest) ε T C J' X' v' G' a)
    (hi : PlaneRate.Incoming i U X b a T z (v' T a) w) :
    Singular U X a T (X' T a) := by
  have ht : Tendsto id (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have ha := Ioo_subset_Icc_self hc.interior
  have hx : Tendsto (fun s => X (s,a)) (𝓝[<] T) (𝓝 (X' T a)) := by
    have hy : ContinuousOn (fun s => X' s a) (Icc ((timingData i).time ε-δ) T) :=
      hr.base.closedX.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs => ⟨hs,ha⟩)
    have hT := hy T (right_mem_Icc.mpr hr.base.start.le)
    have hv := hT.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hr.base.start) Ioo_subset_Icc_self)
    refine hv.tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr.base.start] with s hs
    rw [hp.position s hs.2]
    rfl
  have hq : Tendsto (fun t => graph X (t,a)) (𝓝[<] T) (𝓝 (T,X' T a)) :=
    ht.prodMk_nhds hx
  refine ⟨hq,?_⟩
  rintro ⟨F,hF,he⟩
  have hd : ContinuousAt (fun p => fderiv ℝ F p (0,1)) (T,X' T a) :=
    ((hF.fderiv_right (m := 0) (by decide)).clm_apply contDiffAt_const).continuousAt
  have hl := (ht.const_sub T).smul (hd.tendsto.comp hq)
  rw [sub_self,zero_smul] at hl
  apply hi.coefficient_ne
  refine tendsto_nhds_unique_of_eventuallyEq hi.coefficient hl ?_
  filter_upwards [he] with t het
  simp only [Function.comp_apply,id_eq,het.fderiv_eq]

/-- The label and its traces are outputs, along with the incoming
physical ray. The coefficient in the exact rate is nonzero. -/
def Formation (i : Family) (b D δ r ε T C : ℝ) (S : Set ℝ)
    (R : Set Point) (U : Field) (X : Scalar) : Prop :=
  ∃ (J' X' v' G' A' : FirstContact.Scalar) (a : ℝ) (z : State) (w : Family → ℝ),
    PastEq T (J X) (Function.curry X) (V i U X) (G i U X) (A i U X) J' X' v' G' A' ∧
    (timingData i).Tracks r T J' X' ∧
    (timingData i).JetRegion S D δ r (genuine i rest) ε T R J' X' v' G' A' ∧
    (timingData i).Cusp δ r (genuine i rest) ε T C J' X' v' G' a ∧
    |v' T a - ε * deriv (projected i) (firstLabel i)| ≤ C*ε^2 ∧
    G' T a = genuine i z ∧ PlaneRate.Incoming i U X b a T z (v' T a) w ∧
    Tendsto (fun t => (T-t) • fderiv ℝ U (graph X (t,a)) (0,1)) (𝓝[<] T)
      (𝓝 ((-(genuine i z)⁻¹) • column i z)) ∧
    (-(genuine i z)⁻¹) • column i z ≠ 0 ∧ Singular U X a T (X' T a) ∧
    StrictMonoOn (X' T) (Icc (firstLabel i-r) (firstLabel i+r)) ∧
    deriv (X' T) a = 0 ∧ deriv (deriv (X' T)) a = 0 ∧
    deriv (deriv (deriv (X' T))) a = deriv (deriv (J' T)) a ∧
    0 < deriv (deriv (deriv (X' T))) a ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ioo (firstLabel i-r) (firstLabel i+r),
      |X' T x - X' T a - deriv (deriv (J' T)) a / 6 * (x-a)^3| ≤ M*|x-a|^4

/-- A single amplitude threshold for all four families. The interval
and smallness threshold precede the choice of regular regions. Their
solutions may be restrictions of a single solution. -/
theorem four_endpoints (hS : IsCompact S) (hv : Convex ℝ S)
    (hm : ∀ i, firstLabel i ∈ S) (hD : 0 ≤ D) (hδ : 0 < δ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r, 0 < r → r ≤ r₀ →
      ∃ C : Family → ℝ, (∀ i, 0 < C i) ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ i b T K R U X, Regular i b D δ r ε T K S R U X →
        Formation i b D δ r ε T (C i) S R U X := by
  have h (i : Family) := (timingData i).endpoint_of_open hS hv (hm i)
    ((B_smooth i).of_le (by decide)) ((Q_smooth i).of_le (by decide))
    (genuine_ne i rest_oblique) hD hδ
  choose ρ hρ h using h
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image ρ ⟨Family.leftFast,Finset.mem_univ _⟩
  refine ⟨ρ j,hρ j,?_⟩
  intro r hr hr'
  have h' (i : Family) := h i r hr (hr'.trans (hj i (Finset.mem_univ i)))
  choose C hC h' using h'
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_all.mpr h'] with ε he
  intro i b T K R U X hreg
  obtain ⟨J',X',v',G',A',a,hp,hx,hj,hc⟩ := he i _ _ _ _ _ _ _ hreg.regular_side
  obtain ⟨z,w,hg,hi⟩ := hreg.incoming hp hj hc
  obtain ⟨M,hM,hm⟩ := hp.lipschitz_curvature hj hreg.regular_side
  obtain ⟨h₁,h₂,h₃,hpos⟩ := hc.derivatives hx
  refine ⟨J',X',v',G',A',a,z,w,hp,hx,hj,hc,?_,hg,hi,hi.coefficient,hi.coefficient_ne,
    singular hp hj hc hi,hc.increasing hj hx,h₁,h₂,h₃,hpos,M,hM,fun _ hb => hc.expansion hj hx hM hm hb⟩
  have hh := hc.amplitude
  rw [timingData_P,mul_div_cancel_left₀ _ (genuine_ne i rest_oblique)] at hh
  exact hh

end
end MHDFourCusp.MHD.PlaneEndpoint
