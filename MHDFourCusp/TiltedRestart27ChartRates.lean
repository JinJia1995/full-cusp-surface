import MHDFourCusp.TiltedRestart27ColumnRate
import MHDFourCusp.TiltedMovingFiniteProfile

/-!
# One pressure chart for the physical tube, matrix and zoom limits

The estimates compare points moving in a single time slice.
At a fixed angle, the same pressure minimizer centers the
Cartesian gradient limit and the similarity expansion.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (slab open_sub_closed)
open PressureWord.Top.Joint.Fiber.Lifted (row)
open PressureWord.Top.Joint (clockFactor fastFactor clockFactor_pos)
open PressureWord.Sobolev (poleMatrix)
open FullAtlas (event)
open CubeTrace (signedRealCubeRoot)

theorem chart_rates {ε δ r c C a : ℝ} {P₀ : Problem 2 State}
    (u : Development P₀)
    {T : Angles → ℝ} {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}
    {q : Chart} {m xc : ℝ → ℝ} {z : Angles}
    (hr : 0 < r) (hδ : 0 < δ) (he : 0 < ε) (hc : 0 < c)
    (st : ContDiff ℝ 10 T) (sx : ContDiffOn ℝ 10 Φ (closedStrip (-r) r δ))
    (sf : ContDiffOn ℝ 10 F (closedStrip (-r) r δ))
    (sg : ContDiffOn ℝ 10 G (closedStrip (-r) r δ))
    (read : ∀ x ∈ openStrip (-r) r δ, cartesianImage T Φ x ∈ u.dom ∧
      (F x).1 = u.sol (cartesianImage T Φ x) ∧ DifferentiableAt ℝ u.sol (cartesianImage T Φ x))
    (axis : ∀ y ∈ closedStrip (-r) r δ, ∀ p,
      fderivWithin ℝ Φ (closedStrip (-r) r δ) y p = row q.e (F y) (shiftRate T y.2.1 p) ∧
      fderivWithin ℝ F (closedStrip (-r) r δ) y p = G y (shiftRate T y.2.1 p))
    (ha : a ∈ Ioo (-(r/2)) (r/2)) (lim : Tendsto m (𝓝[<] (T z)) (𝓝 a))
    (slices : ∀ t ∈ Ioo (T z-δ) (T z),
      let J := fun v => (F (t-T z,z,v)).2.1.1
      Tube.Slice J (r/2) c C (ε*(T z-t)) a ∧ Tube.Minimizes J (r/2) (m t) ∧
        xc t = Φ (t-T z,z,m t))
    (sr : ContinuousAt (row q.e) (F (0,z,a)))
    (fall : 0 < -(G (0,z,a) et).2.1.1)
    (vector : (G (0,z,a) ea).1 = q.e.vector (pressureArgs (F (0,z,a)))) :
    let τ := T z
    let H := G (0,z,a)
    let d₀ := -(H et).2.1.1
    let β := fderiv ℝ (slopeJ G) (z,a) (0,1)/6
    let R := (H ea).1
    let J := fun t v => (F (t-τ,z,v)).2.1.1
    let P := fun t v => Φ (t-τ,z,v)
    let U := fun t v => u.sol (event t (P t v) z)
    let σ := Zoom.scale d₀ τ
    let l := Zoom.label m d₀ τ
    let lo := Tube.lower c
    let hi := Tube.upper c C
    J τ a = 0 ∧
    (∀ v ∈ Tube.Labels (r/2), c*(v-a)^2 ≤ J τ v ∧ J τ v ≤ C*(v-a)^2 ∧
        (J τ v = 0 ↔ v = a)) ∧
    (∀ t ∈ Ioo (τ-δ) τ, ∀ v ∈ Tube.Labels (r/2),
      let η := v-m t
      let h := ε*(τ-t)
      HasDerivAt (P t) (J t v) v ∧ 0 < J t v ∧
      lo*η^2+lo*h ≤ J t v ∧ J t v ≤ hi*η^2+hi*h ∧
      lo/3*|η|^3+lo*h*|η| ≤ |P t v-xc t| ∧ |P t v-xc t| ≤ hi/3*|η|^3+hi*h*|η|) ∧
    Tendsto (fun t => J t (m t)/(τ-t)) (𝓝[<] τ) (𝓝 d₀) ∧
    Tendsto (fun t => u.sol (event t (xc t) z)) (𝓝[<] τ) (𝓝 (F (0,z,a)).1) ∧
    Tendsto (fun t => (τ-t) • fderiv ℝ u.sol (event t (xc t) z))
      (𝓝[<] τ) (𝓝 (poleMatrix q (F (0,z,a)) (H et))) ∧
    ∀ B : ℝ, 0 < B →
    (∀ᶠ t in 𝓝[<] τ, ∀ s ∈ Icc (-B) B, event t (P t (l t s)) z ∈ u.dom) ∧
    TendstoUniformlyOn (fun t s => J t (l t s)/(σ t)^2)
      (fun s => 1+3*β*s^2) (𝓝[<] τ) (Icc (-B) B) ∧
    TendstoUniformlyOn (fun t s => (P t (l t s)-P t (m t))/(σ t)^3)
      (fun s => s+β*s^3) (𝓝[<] τ) (Icc (-B) B) ∧
    TendstoUniformlyOn (fun t s => (σ t)⁻¹ • (U t (l t s)-U t (m t)))
      (fun s => s • R) (𝓝[<] τ) (Icc (-B) B) := by
  intro τ H d₀ β R J P U σ l lo hi
  have inside := Ioo_subset_Icc_self ha
  have inner := half_radius hr inside
  have normal (y) (hy : y ∈ closedStrip (-r) r δ) :
      fderivWithin ℝ Φ (closedStrip (-r) r δ) y ea = (F y).2.1.1 ∧
      fderivWithin ℝ F (closedStrip (-r) r δ) y ea = G y ea := by
    have ax := axis _ hy ea
    rw [show shiftRate T y.2.1 ea = ea by simp [shiftRate,ea],row_normal] at ax
    exact ax
  have temporal (y) (hy : y ∈ closedStrip (-r) r δ) :
      fderivWithin ℝ F (closedStrip (-r) r δ) y et = G y et := by
    rw [(axis _ hy et).2]
    simp [shiftRate,et]
  have absolute (t) (ht : t ∈ Ioo (τ-δ) τ) (v) (hv : v ∈ Ioo (-r) r) :
      event t (P t v) z ∈ u.dom ∧ (F (t-τ,z,v)).1 = U t v := by
    have active : ((t-τ,z,v) : X) ∈ openStrip (-r) r δ :=
      ⟨⟨by change -δ < t-τ; linarith only [ht.1],sub_neg.mpr ht.2⟩,hv⟩
    have fact := read _ active
    have eq : cartesianImage T Φ (t-τ,z,v) = event t (P t v) z := by
      change event (τ+(t-τ)) (P t v) z = _
      rw [add_comm τ,sub_add_cancel]
    rw [eq] at fact
    exact ⟨fact.1,fact.2.1⟩
  have marks (t) (ht : t ∈ Ioo (τ-δ) τ) :
      m t ∈ Tube.Labels (r/2) ∧ xc t = P t (m t) :=
    ⟨(slices t ht).2.1.1,(slices t ht).2.2⟩
  obtain ⟨zero,bounds,rate⟩ := limiting_pole_rate (z := z) (c := c) (C := C) (ε := ε)
    hr hδ lim sf sg.continuousOn temporal
    (fun t ht => ⟨(slices t ht).1,(slices t ht).2.1⟩)
  have top : (F (0,z,a)).2.1.1 = 0 := by
    change (F (T z-T z,z,a)).2.1.1 = 0 at zero
    rwa [sub_self] at zero
  have matrix := moving_pole (q := q) (sol := u.sol) hr hδ st sx sf sg.continuousOn
    (fun y hy => (read _ hy).2) axis inside lim marks sr top fall vector rate
  refine ⟨zero,?_,?_,rate,?_,matrix,?_⟩
  · intro v hv
    obtain ⟨low,high⟩ := bounds v hv
    refine ⟨low,high,⟨?_,by rintro rfl; exact zero⟩⟩
    intro hz
    by_contra ne
    exact (not_le.mpr (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)))) (low.trans_eq hz)
  · intro t ht v hv η h
    have deriv (x) (hx : x ∈ Tube.Labels (r/2)) : HasDerivAt (P t) (J t x) x :=
      (Zoom.strip_letters (z := z) sx sf sg normal ht (half_radius hr hx)).1
    obtain ⟨sl,mn,loc⟩ := slices t ht
    have pos := (mul_pos hc (add_pos_of_pos_of_nonneg (mul_pos he (sub_pos.mpr ht.2))
      (sq_nonneg (v-a)))).trans_le (sl.bounds v hv).1
    rw [loc]
    exact ⟨deriv v hv,pos,(sl.moving mn hv).1,(sl.moving mn hv).2,sl.displacement mn deriv hv⟩
  · have path := review_left (z := z) hr hδ inside lim (fun t ht => (marks t ht).1)
    have top : ((0,z,a) : X) ∈ closedStrip (-r) r δ := ⟨⟨neg_lt_zero.mpr hδ,le_rfl⟩,inner⟩
    refine ((sf.continuousOn _ top).tendsto.comp path).fst_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self τ hδ)] with t ht
    rw [(marks t ht).2]
    exact (absolute t ht _ (half_radius hr (marks t ht).1)).2
  · have formula := Zoom.finite_profile u T Φ F G z a r δ m hr hδ ha sx sf sg normal absolute
      lim (fun t ht => (slices t ht).2.1) fall rate
    unfold β
    rw [slope_deriv hδ sg (x := (z,a)) inner]
    exact formula

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.chart_rates
