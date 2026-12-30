import MHDFourCusp.TiltedMovingIntegrated
import MHDFourCusp.TiltedMovingLetters

/-!
# Actual mixed field limits along a moving center

Uniformity is proved on every fixed bounded interval of the
magnified coordinate, with all derivatives coming from the
original physical field on the union of the supporting charts.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X ea)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open Roof (below slab terminal sectionAt follow inset)
open Lifted (readSpacing)
open scoped ContDiff

namespace Zoom

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {d τ t₀ R a b B : ℝ} {A : ℝ → ℝ} {T q : Angles → ℝ} {z : Angles} {f : X → E}

theorem follows (hR : 0 < R) (lim : Tendsto A (𝓝[<] (t₀+T z)) (𝓝 (q z))) (d : ℝ)
    (inside : q z ∈ Ioo a b) (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (g : Continuous T) (sm : ∀ x ∈ below T a b, ContDiffAt ℝ ∞ f x)
    (pay : ∀ x ∈ below T a b, ‖fderiv ℝ f x‖ ≤ B) :
    TendstoUniformlyOn (fun t s => f (point A d t₀ T z t s)) (fun _ => follow T q f z)
      (𝓝[<] (t₀+T z)) (Icc (-R) R) := by
  have un := (Roof.uniform hτ lo sm pay).1
  have cont : ContinuousOn (terminal T f) (slab a b) := by
    apply un.continuousOn
    filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr hτ)] with r hr y hy
    have h : Continuous (inset T r) := (Roof.graph_smooth
      (show ContDiff ℝ 0 T from contDiff_zero.mpr g)).continuous.add continuous_const
    exact ((sm _ (Roof.inset_mem lo hr hy)).continuousAt.comp h.continuousAt).continuousWithinAt
  exact profile hR lim d inside un (cont.continuousAt ((Roof.open_slab a b).mem_nhds inside))

end Zoom

variable {ε t₀ κ k B R r : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
    {a b : Strip.Point 2} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point} {z : Angles} {A : ℝ → ℝ}

namespace CenteredPencil

variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

theorem zoom_limits (hR : 0 < R) (g : Continuous T)
    (lim : Tendsto A (𝓝[<] (t₀+T z)) (𝓝 (h.label z)))
    (sm : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field x)
    (pay : ∀ x ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j h.field x‖ ≤ B) :
    let l := Zoom.label A (h.dStar z) (t₀+T z)
    TendstoUniformlyOn (fun t s => h.column z t (l t s)) (fun _ => h.FStar z)
      (𝓝[<] (t₀+T z)) (Icc (-R) R) ∧
    TendstoUniformlyOn (fun t s => h.second z t (l t s)) (fun _ => 6*h.betaStar z)
      (𝓝[<] (t₀+T z)) (Icc (-R) R) := by
  intro l
  have hτ : 0 < T 0/4 := div_pos (h.duration 0).1 (by norm_num)
  have sm₁ (x) (hx : x ∈ below T (a 0) (b 0)) : ContDiffAt ℝ ∞ (fderiv ℝ h.field) x :=
    (sm x hx).fderiv_right (by simp)
  have sm₂ (x) (hx : x ∈ below T (a 0) (b 0)) :
      ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ h.field)) x :=
    (sm₁ x hx).fderiv_right (by simp)
  have fee₁ (x) (hx : x ∈ below T (a 0) (b 0)) := pay x hx (0+1+1) (by decide)
  have fee₂ (x) (hx : x ∈ below T (a 0) (b 0)) := pay x hx (0+1+1+1) le_rfl
  simp_rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at fee₁ fee₂
  have first := Zoom.follows (q := h.label) (z := z) (T := T) hR lim (h.dStar z)
    (h.label_inside z) hτ h.floor g sm₁ fee₁
  have second := Zoom.follows (q := h.label) (z := z) (T := T) hR lim (h.dStar z)
    (h.label_inside z) hτ h.floor g sm₂ fee₂
  let π : (X →L[ℝ] Q) →L[ℝ] State :=
    (ContinuousLinearMap.fst ℝ State _).comp (ContinuousLinearMap.apply ℝ Q ea)
  let j : (X →L[ℝ] X →L[ℝ] Q) →L[ℝ] ℝ :=
    readSpacing.comp ((ContinuousLinearMap.apply ℝ Q ea).comp
      (ContinuousLinearMap.apply ℝ (X →L[ℝ] Q) ea))
  have one := Zoom.postcompose (f := π) first π.continuous.continuousAt
  have two := Zoom.postcompose (f := j) second j.continuous.continuousAt
  refine ⟨one,?_⟩
  have eq : 6*h.betaStar z = j (follow T h.label (fderiv ℝ (fderiv ℝ h.field)) z) := by
    change 6 * (j (follow T h.label (fderiv ℝ (fderiv ℝ h.field)) z) / 6) = _
    ring
  rw [eq]
  exact two

theorem scaled_profile (started : 0 < t₀) (hR : 0 < R)
    (_hr : 0 < r) (left : a 0 = -r) (right : b 0 = r)
    (g : Continuous T) (hd : 0 < h.dStar z)
    (lim : Tendsto A (𝓝[<] (t₀+T z)) (𝓝 (h.label z)))
    (run : ∀ t ∈ Ico t₀ (t₀+T z), Tube.Minimizes (h.spacingAt z t) r (A t))
    (rate : Tendsto (fun t => h.spacingAt z t (A t)/(t₀+T z-t)) (𝓝[<] (t₀+T z)) (𝓝 (h.dStar z)))
    (sm : ∀ x ∈ below T (a 0) (b 0), ContDiffAt ℝ ∞ h.field x)
    (pay : ∀ x ∈ below T (a 0) (b 0), ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j h.field x‖ ≤ B) :
    let τ := t₀+T z
    let σ := Zoom.scale (h.dStar z) τ
    let l := Zoom.label A (h.dStar z) τ
    let U := fun t => u.sol ∘ h.physicalPoint z t
    (∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc (-R) R, h.physicalPoint z t (l t s) ∈ u.dom) ∧
    TendstoUniformlyOn (fun t s => h.spacingAt z t (l t s) / (σ t)^2)
      (fun s => 1+3*h.betaStar z*s^2) (𝓝[<] τ) (Icc (-R) R) ∧
    TendstoUniformlyOn
      (fun t s => (h.longitudeAt z t (l t s)-h.longitudeAt z t (A t))/(σ t)^3)
      (fun s => s+h.betaStar z*s^3) (𝓝[<] τ) (Icc (-R) R) ∧
    TendstoUniformlyOn (fun t s => (σ t)⁻¹ • (U t (l t s)-U t (A t)))
      (fun s => s • h.FStar z) (𝓝[<] τ) (Icc (-R) R) := by
  intro τ σ l U
  have live : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo t₀ (t₀+T z) := Ioo_mem_nhdsLT (lt_add_of_pos_right t₀ (h.duration z).1)
  have room := Zoom.shrinks hR lim (h.dStar z) (isOpen_Ioo.mem_nhds (h.label_inside z))
  have deriv := (live.and room).mono (fun t ht => fun s hs =>
    h.letters started sm ht.1 (ht.2 s hs))
  have station : ∀ᶠ t in 𝓝[<] τ, h.first z t (A t) = 0 := by
    filter_upwards [live,lim.eventually (isOpen_Ioo.mem_nhds (h.label_inside z))] with t ht inside
    have min : IsLocalMin (h.spacingAt z t) (A t) :=
      eventually_of_mem (Icc_mem_nhds (left ▸ inside.1) (right ▸ inside.2))
        (fun l hl => (run t ⟨ht.1.le,ht.2⟩).2 l hl)
    exact min.hasDerivAt_eq_zero (h.letters started sm ht inside).2.1
  obtain ⟨col,bend⟩ := h.zoom_limits hR g lim sm pay
  have s₁ := Zoom.normalized_first hd hR station
    (deriv.mono fun t ht => fun s hs => (ht s hs).2.2.1) bend
  have s₀ := Zoom.normalized_spacing hd hR rate
    (deriv.mono fun t ht => fun s hs => (ht s hs).2.1) s₁
  refine ⟨?_,s₀,Zoom.normalized_position hd hR (deriv.mono
    fun t ht => fun s hs => (ht s hs).1) s₀,Zoom.normalized_state hd hR (deriv.mono
      fun t ht => fun s hs => (ht s hs).2.2.2) col⟩
  filter_upwards [live,room] with t ht inside
  intro s hs
  exact (h.physical_read started z ⟨ht.1.le,ht.2⟩ (Ioo_subset_Icc_self (inside s hs))).2.2.1

end CenteredPencil
#print axioms CenteredPencil.zoom_limits
#print axioms CenteredPencil.scaled_profile
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
