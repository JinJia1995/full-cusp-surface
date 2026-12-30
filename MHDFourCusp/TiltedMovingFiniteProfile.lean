import MHDFourCusp.TiltedMovingFiniteZoom

/-!
# Similarity limits on a finite-order physical development

The minimum-rate input is at the moving minimum alone. The full
profiles on bounded intervals follow from two label differentiations
of spacing and integrations of the physical position and state.
-/
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Zoom
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open FullSine (X ea et)
open Roof (closedStrip unique_closed)
open Lifted (readSpacing)
open scoped ContDiff

theorem strip_limits {r δ τ d L R : ℝ} {A : ℝ → ℝ} {z : Angles} {G : X → X →L[ℝ] Q}
    (hd : 0 < δ) (hR : 0 < R) (inside : L ∈ Ioo (-r) r)
    (lim : Tendsto A (𝓝[<] τ) (𝓝 L))
    (sg : ContDiffOn ℝ 10 G (closedStrip (-r) r δ)) :
    let l := label A d τ
    let D := fderivWithin ℝ G (closedStrip (-r) r δ)
    let β := (D (0,z,L) ea ea).2.1.1 / 6
    TendstoUniformlyOn (fun t s => (G (t-τ,z,l t s) ea).1)
      (fun _ => (G (0,z,L) ea).1) (𝓝[<] τ) (Icc (-R) R) ∧
    TendstoUniformlyOn (fun t s => (D (t-τ,z,l t s) ea ea).2.1.1)
      (fun _ => 6*β) (𝓝[<] τ) (Icc (-R) R) := by
  intro l D β
  have one := strip_profile (z := z) hd hR inside lim d sg.continuousOn
  have two := strip_profile (z := z) hd hR inside lim d
    (sg.continuousOn_fderivWithin (unique_closed _ _ _) (by decide))
  let π : (X →L[ℝ] Q) →L[ℝ] State :=
    (ContinuousLinearMap.fst ℝ State _).comp (ContinuousLinearMap.apply ℝ Q ea)
  let j : (X →L[ℝ] X →L[ℝ] Q) →L[ℝ] ℝ :=
    readSpacing.comp ((ContinuousLinearMap.apply ℝ Q ea).comp
      (ContinuousLinearMap.apply ℝ (X →L[ℝ] Q) ea))
  refine ⟨postcompose (f := π) one π.continuous.continuousAt,?_⟩
  have eq : 6*β = j (D (0,z,L)) := by
    change 6 * (j (D (0,z,L)) / 6) = _
    ring
  rw [eq]
  exact postcompose (f := j) two j.continuous.continuousAt

theorem finite_profile {P : FullBoundary.Problem 2 State}
    (u : Development P)
    (T : Angles → ℝ) (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q)
    (z : Angles) (L r δ : ℝ) (m : ℝ → ℝ)
    (hr : 0 < r) (hδ : 0 < δ) (inside : L ∈ Ioo (-(r/2)) (r/2))
    (sx : ContDiffOn ℝ 10 Φ (closedStrip (-r) r δ))
    (sf : ContDiffOn ℝ 10 F (closedStrip (-r) r δ))
    (sg : ContDiffOn ℝ 10 G (closedStrip (-r) r δ))
    (der : ∀ y ∈ closedStrip (-r) r δ,
      fderivWithin ℝ Φ (closedStrip (-r) r δ) y ea = (F y).2.1.1 ∧
      fderivWithin ℝ F (closedStrip (-r) r δ) y ea = G y ea)
    (read : ∀ t ∈ Ioo (T z-δ) (T z), ∀ v ∈ Ioo (-r) r,
      let y := (t-T z,z,v)
      let q := event t (Φ y) z
      q ∈ u.dom ∧ (F y).1 = u.sol q)
    (lim : Tendsto m (𝓝[<] (T z)) (𝓝 L))
    (min : ∀ t ∈ Ioo (T z-δ) (T z),
      Tube.Minimizes (fun v => (F (t-T z,z,v)).2.1.1) (r/2) (m t)) :
    let τ := T z
    let d := -((G (0,z,L) et).2.1.1)
    let β := (fderivWithin ℝ G (closedStrip (-r) r δ) (0,z,L) ea ea).2.1.1 / 6
    let V := (G (0,z,L) ea).1
    let J := fun t v => (F (t-τ,z,v)).2.1.1
    let P := fun t v => Φ (t-τ,z,v)
    let U := fun t v => u.sol (event t (P t v) z)
    let σ := scale d τ
    let l := label m d τ
    0 < d →
    Tendsto (fun t => J t (m t)/(τ-t)) (𝓝[<] τ) (𝓝 d) →
    ∀ R : ℝ, 0 < R →
    (∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc (-R) R, event t (P t (l t s)) z ∈ u.dom) ∧
    TendstoUniformlyOn (fun t s => J t (l t s)/(σ t)^2)
      (fun s => 1+3*β*s^2) (𝓝[<] τ) (Icc (-R) R) ∧
    TendstoUniformlyOn (fun t s => (P t (l t s)-P t (m t))/(σ t)^3)
      (fun s => s+β*s^3) (𝓝[<] τ) (Icc (-R) R) ∧
    TendstoUniformlyOn (fun t s => (σ t)⁻¹ • (U t (l t s)-U t (m t)))
      (fun s => s • V) (𝓝[<] τ) (Icc (-R) R) := by
  intro τ d β V J P U σ l hd rate R hR
  have inner : L ∈ Ioo (-r) r :=
    ⟨by linarith only [inside.1,hr],by linarith only [inside.2,hr]⟩
  have live : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo (T z-δ) (T z) := Ioo_mem_nhdsLT (sub_lt_self _ hδ)
  have room := shrinks hR lim d (isOpen_Ioo.mem_nhds inner)
  have deriv := (live.and room).mono (fun t ht => fun s hs =>
    strip_letters (z := z) sx sf sg der ht.1 (ht.2 s hs))
  let D := fun t v => (G (t-τ,z,v) ea).2.1.1
  have station : ∀ᶠ t in 𝓝[<] τ, D t (m t) = 0 := by
    filter_upwards [live,lim.eventually (isOpen_Ioo.mem_nhds inside),
      lim.eventually (isOpen_Ioo.mem_nhds inner)] with t ht center hv
    have localMin : IsLocalMin (J t) (m t) :=
      eventually_of_mem (Icc_mem_nhds center.1 center.2) (fun v h => (min t ht).2 v h)
    exact localMin.hasDerivAt_eq_zero (strip_letters (z := z) sx sf sg der ht hv).2.1
  obtain ⟨col,bend⟩ := strip_limits (z := z) (d := d) hδ hR inner lim sg
  let H := fun t v => (fderivWithin ℝ G (closedStrip (-r) r δ) (t-τ,z,v) ea ea).2.1.1
  let C := fun t v => (G (t-τ,z,v) ea).1
  have s₁ := normalized_first (D := D) (H := H) (β := β) hd hR station
    (deriv.mono fun t ht => fun s hs => (ht s hs).2.2.1) bend
  have s₀ := normalized_spacing (D := D) (J := J) (β := β) hd hR rate
    (deriv.mono fun t ht => fun s hs => (ht s hs).2.1) s₁
  have st := normalized_state hd hR (U := fun t v => (F (t-τ,z,v)).1) (V := C) (F := V)
    (deriv.mono fun t ht => fun s hs => (ht s hs).2.2.2) col
  refine ⟨?_,s₀,normalized_position hd hR (P := P) (J := J) (β := β) (deriv.mono
    fun t ht => fun s hs => (ht s hs).1) s₀,st.congr ?_⟩
  · filter_upwards [live,room] with t ht hv
    exact fun s hs => (read t ht _ (hv s hs)).1
  · filter_upwards [live,room,lim.eventually (isOpen_Ioo.mem_nhds inner)] with t ht hv hm
    intro s hs
    exact congrArg (fun a : State => (σ t)⁻¹ • a)
      (congrArg₂ (· - ·) (read t ht _ (hv s hs)).2 (read t ht _ hm).2)

#print axioms strip_limits
#print axioms finite_profile
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Zoom
end

