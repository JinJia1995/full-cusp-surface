import MHDFourCusp.FirstContact
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Passing derivatives to the last label interval

Extend scalar jets from the open past using their Lipschitz bounds.
The extension past the final time has no physical meaning. On the top
face we identify the extensions of the label derivatives by uniform
convergence. No time derivative of an arbitrary extension is used.
-/

set_option autoImplicit false
namespace MHDFourCusp.FirstContact
open Set Filter
open scoped Topology NNReal
noncomputable section

abbrev Scalar := ℝ → ℝ → ℝ

namespace Window
def past (w : Window) (T : ℝ) := Ico w.left T ×ˢ w.band
def inside (w : Window) := Ioo (w.a₀-w.r) (w.a₀+w.r)

theorem past_convex (w : Window) (T : ℝ) : Convex ℝ (w.past T) :=
  (convex_Ico _ _).prod (convex_Icc _ _)

theorem inside_sub (w : Window) : w.inside ⊆ w.band := Ioo_subset_Icc_self
end Window

structure Trace (w : Window) (T : ℝ) (f g : Scalar) (C : ℝ≥0) : Prop where
  lip : LipschitzWith C (Function.uncurry g)
  eq : EqOn (Function.uncurry f) (Function.uncurry g) (w.past T)

namespace Trace
variable {w : Window} {T : ℝ} {f g f₁ g₁ : Scalar} {C D : ℝ≥0}

theorem of_bound (hf : ∀ p ∈ w.past T, DifferentiableAt ℝ (Function.uncurry f) p)
    (hb : ∀ p ∈ w.past T, ‖fderiv ℝ (Function.uncurry f) p‖₊ ≤ C) :
    ∃ g, Trace w T f g C := by
  obtain ⟨G,hG,he⟩ := ((w.past_convex T).lipschitzOnWith_of_nnnorm_fderiv_le hf hb).extend_real
  exact ⟨Function.curry G,hG,he⟩

theorem uniform (h : Trace w T f g C) (ht : w.left < T) :
    TendstoUniformlyOn f (g T) (𝓝[<] T) w.band := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε he
  have hf : Tendsto (fun t : ℝ => (C:ℝ)*dist T t) (𝓝[<] T) (𝓝 0) := by
    simpa using ((continuous_const.mul (continuous_const.dist continuous_id)) :
      Continuous (fun t : ℝ => (C:ℝ)*dist T t)).continuousWithinAt (s := Iio T) (x := T) |>.tendsto
  filter_upwards [hf.eventually (gt_mem_nhds he),Ioo_mem_nhdsLT ht] with t hε hs
  intro a ha
  have hfg : f t a = g t a := h.eq (show (t,a) ∈ w.past T from ⟨Ioo_subset_Ico_self hs,ha⟩)
  rw [hfg]
  apply lt_of_le_of_lt _ hε
  simpa [Prod.dist_eq, max_eq_left dist_nonneg] using h.lip.dist_le_mul (T,a) (t,a)

theorem limit (h : Trace w T f g C) (ht : w.left < T) {a : ℝ} (ha : a ∈ w.band) :
    Tendsto (fun s => f s a) (𝓝[<] T) (𝓝 (g T a)) :=
  (h.uniform ht).tendsto_at ha

theorem derivative (h : Trace w T f g C) (h₁ : Trace w T f₁ g₁ D)
    (ht : w.left < T)
    (hd : ∀ s ∈ Ioo w.left T, ∀ a ∈ w.inside, HasDerivAt (f s) (f₁ s a) a)
    {a : ℝ} (ha : a ∈ w.inside) : HasDerivAt (g T) (g₁ T a) a := by
  have hu := (h₁.uniform ht).mono w.inside_sub
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu
    (eventually_of_mem (Ioo_mem_nhdsLT ht) hd)
    (fun _ hx => h.limit ht (w.inside_sub hx)) ha

/-- At a = b the limiting second derivative is the curvature of the
actual limiting spacing. -/
theorem second {E : ℝ≥0} {f₂ g₂ : Scalar} (h : Trace w T f g C) (h₁ : Trace w T f₁ g₁ D)
    (h₂ : Trace w T f₂ g₂ E) (ht : w.left < T)
    (hd : ∀ s ∈ Ioo w.left T, ∀ a ∈ w.inside, HasDerivAt (f s) (f₁ s a) a)
    (hd₁ : ∀ s ∈ Ioo w.left T, ∀ a ∈ w.inside, HasDerivAt (f₁ s) (f₂ s a) a)
    {b : ℝ} (hb : b ∈ w.inside) : deriv (deriv (g T)) b = g₂ T b := by
  have he : g₁ T =ᶠ[𝓝 b] deriv (g T) := by
    filter_upwards [isOpen_Ioo.mem_nhds hb] with a ha
    exact (h.derivative h₁ ht hd ha).deriv.symm
  exact ((h₁.derivative h₂ ht hd₁ hb).congr_of_eventuallyEq he.symm).deriv

end Trace

variable {w : Window} {T : ℝ} {S : Set (ℝ × ℝ)} {J F G : Scalar}

/-- All the hypotheses in this statement are on the regular side.
No vanishing of J is prescribed. -/
structure RegularPast (w : Window) (T : ℝ) (S : Set (ℝ × ℝ)) (J : Scalar) : Prop where
  start : w.left < T
  times : ∀ p ∈ S, p.1 ∈ Ico w.left T
  common : w.past T ⊆ S
  positive : ∀ p ∈ S, 0 < J p.1 p.2
  upper : ∀ s ∈ Ico w.left T, J s w.a₀ ≤ -w.ε*w.k*(s-w.t₀) + w.C*w.ε^2
  lower : ∀ p ∈ S, w.η * (p.2-w.a₀)^2 - w.ε*w.k*(p.1-w.t₀) - w.C*w.ε^2 ≤ J p.1 p.2
  continuation : ∀ d : ℝ, 0 < d → (∀ p ∈ S, d ≤ J p.1 p.2) → w.t₀ + w.δ ≤ T

def cap (J F : Scalar) (T : ℝ) (t a : ℝ) := if t < T then J t a else F T a

theorem RegularPast.closed {C : ℝ≥0} (h : RegularPast w T S J) (hf : Trace w T J F C) :
    Truncation w T S (cap J F T) := by
  have he (p) (hp : p ∈ S) : cap J F T p.1 p.2 = J p.1 p.2 := if_pos (h.times p hp).2
  refine ⟨h.start,h.times,h.common,?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [he p hp]
    exact h.positive p hp
  · intro t ht
    rw [cap, if_pos ht.2]
    exact h.upper t ht
  · intro p hp
    rw [he p hp]
    exact h.lower p hp
  · exact fun d hd hl => h.continuation d hd fun p hp => (hl p hp).trans_eq (he p hp)
  · apply hf.lip.continuous.continuousOn.congr
    rintro ⟨t,a⟩ ⟨⟨h₁,h₂⟩,ha⟩
    change cap J F T t a = F t a
    change t ≤ T at h₂
    rcases h₂.eq_or_lt with rfl|ht
    · simp [cap]
    · rw [cap, if_pos ht]
      exact hf.eq (show (t,a) ∈ w.past T from ⟨⟨h₁,ht⟩,ha⟩)

def BoundedJet (w : Window) (T : ℝ) (J : Scalar) : Prop :=
  ∃ C : ℝ≥0, ∀ p ∈ w.past T, DifferentiableAt ℝ (Function.uncurry J) p ∧
    ‖fderiv ℝ (Function.uncurry J) p‖₊ ≤ C

theorem BoundedJet.extend (h : BoundedJet w T J) : ∃ C F, Trace w T J F C := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,Trace.of_bound (fun p hp => (h p hp).1) (fun p hp => (h p hp).2)⟩

theorem RegularPast.first_zero {μ : ℝ} (h : RegularPast w T S J) (hμ : 0 < μ)
    (hJ : BoundedJet w T J) (hF : BoundedJet w T F) (hG : BoundedJet w T G)
    (hd : ∀ s ∈ Ioo w.left T, ∀ a ∈ w.inside, HasDerivAt (J s) (F s a) a)
    (hd' : ∀ s ∈ Ioo w.left T, ∀ a ∈ w.inside, HasDerivAt (F s) (G s a) a)
    (hc : ∀ s ∈ Ioo w.left T, ∀ a ∈ w.inside, μ ≤ G s a) :
    ∃ J₀, Truncation w T S J₀ ∧ (∀ t < T, J₀ t = J t) ∧
      (∀ a ∈ w.inside, μ ≤ deriv (deriv (J₀ T)) a) ∧
      (∃! a, a ∈ w.band ∧ J₀ T a = 0) := by
  obtain ⟨_,J',hJ'⟩ := hJ.extend
  obtain ⟨_,F',hF'⟩ := hF.extend
  obtain ⟨_,G',hG'⟩ := hG.extend
  have tr := h.closed hJ'
  have hcurv (a : ℝ) (ha : a ∈ w.inside) :
      μ ≤ deriv (deriv (cap J J' T T)) a := by
    have he : cap J J' T T = J' T := by ext x; simp [cap]
    rw [he, hJ'.second hF' hG' h.start hd hd' ha]
    apply ge_of_tendsto (hG'.limit h.start (w.inside_sub ha))
    exact eventually_of_mem (Ioo_mem_nhdsLT h.start) fun s hs => hc s hs a ha
  exact ⟨_,tr,fun t ht => funext fun _ => if_pos ht,hcurv,
    tr.unique fun a ha => hμ.trans_le (hcurv a ha)⟩

end
end MHDFourCusp.FirstContact
