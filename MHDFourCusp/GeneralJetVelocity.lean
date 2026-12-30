import MHDFourCusp.GeneralLateVelocity

/-!
# Uniform physical position expansion

Integrate the constant leading velocity starting at the separation
event of the same ray. The short interval contributes an error O(ε),
including the term from extending the corrected speed back to zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile Background X α Y event Entrance)
open PlaneFlow (Below)
open PlaneEquations (Point)
open scoped ContDiff

theorem shifted_position {T : ℝ → ℝ} {U : Profile} {K : Set State} {b : ℝ}
    {z : Point} {i : Family} {τ ε L C V H M : ℝ}
    (bg : Background T U b K) (hz : Below T z) (ht : 0 ≤ τ) (hτ : τ ≤ z.1)
    (hL : z.1-τ ≤ L/ε) (he : 0 < ε) (hC : 0 ≤ C) (hv : |V| ≤ M)
    (hi : |Y U i z τ - (α U i z + c b i * τ)| ≤ H*ε)
    (hs : ∀ s ∈ Icc τ z.1,
      |PlaneRays.along U i z i s - c b i - ε * V| ≤ C*ε^2) :
    |z.2 - (α U i z + c b i*z.1 + ε*z.1*V)| ≤ (C*L+H+τ*M)*ε := by
  let f := fun s => Y U i z s - (α U i z + c b i * s + ε*s*V)
  let g := fun s => PlaneRays.along U i z i s - c b i - ε * V
  have hd (s) (h : s ∈ Icc τ z.1) : HasDerivWithinAt f (g s) (Icc τ z.1) s := by
    have hw := (bg.ray_ode i hz (Icc_subset_Icc_left ht h)).sub
      ((((hasDerivAt_id' s).const_mul (c b i)).const_add (α U i z)).add
        (((hasDerivAt_id' s).const_mul ε).mul_const V))
    rw [mul_one,mul_one,←sub_sub] at hw
    exact hw.hasDerivWithinAt
  have hb (s) (h : s ∈ Icc τ z.1) : ‖g s‖ ≤ C*ε^2 := by
    rw [Real.norm_eq_abs]; exact hs s h
  have hd' := (convex_Icc τ z.1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr hτ) (right_mem_Icc.mpr hτ)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hτ)] at hd'
  have h₁ : |f z.1-f τ| ≤ C*L*ε :=
    hd'.trans ((mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (by field_simp; ring))
  have h₂ : |f τ| ≤ H*ε+τ*M*ε := by
    unfold f
    rw [←sub_sub]
    refine (abs_sub _ _).trans (add_le_add hi ?_)
    rw [abs_mul,abs_of_nonneg (mul_nonneg he.le ht)]
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring)
  have heq : f z.1 = z.2 - (α U i z + c b i*z.1 + ε*z.1*V) :=
    congrArg (fun t => t - _) ((bg.velocity i).at_end hz)
  rw [←heq]
  have tri := abs_sub_le (f z.1) (f τ) 0
  rw [sub_zero,sub_zero] at tri
  exact tri.trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem position_expansion {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {R A τ δ L : ℝ} {K : Set State}
    (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hr : 0 ≤ R) (hs : ∀ p x, R < |x| → φ p x = 0)
    (hk : IsCompact K) (hv : Convex ℝ K) (hz : K ⊆ zone)
    (hK : ∀ p, background (b p) ∈ K)
    (e : Entrance K τ A δ) (ha : R * Entry.radius δ 3 < A)
    (hA : R ≤ A) (ht : 4*A < τ) (hl : 0 ≤ L) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Background T U (b p) K → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε → ∀ i, |α U i z| ≤ A →
        let a := α U i z
        |z.2 - (a + c (b p) i*z.1 + ε*z.1*velocityShift (b p) (φ p) i a)| ≤ E*ε := by
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  obtain ⟨C,hC,late⟩ := outgoing_velocity hb hc h hf hr hs hk hv hz hK e ha hA ht hl
  obtain ⟨G,co⟩ := StrongEstimate.compact_coeff hk ho
  obtain ⟨S,hS,speed⟩ := speed_cost hk hv ho
  obtain ⟨D,F,hD,_,win⟩ := windows hb hc h hf hs 0 hk ho e.time_pos
  have hj (i) : LabelJets (fun p => velocityShift (b p) (φ p) i) :=
    (LabelJets.const (genuine_continuous hb hc i)).mul
      (projection_jets hb hc (profile_jets h hf) i)
  obtain ⟨M,hM,shift⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => (hj i).trace_bound A)).exists
  let H := Window.shiftCost G S D τ
  have hH : 0 ≤ H := by
    have hG := co.total_nonneg
    have hT := e.time_pos
    unfold H Window.shiftCost
    positivity
  refine ⟨C*L+H+τ*M,by have := e.time_pos; positivity,?_⟩
  filter_upwards [late,win,self_mem_nhdsWithin] with ε hv' hw he
  intro p T U bg hp h₀ z hbelow hτ hL i hi
  have hy : τ ∈ Icc 0 z.1 := ⟨e.time_pos.le,hτ⟩
  have h₁ := (hw p T U bg hp h₀).position co (hK p) hS.le speed
    (bg.event_below i hbelow hy) le_rfl i
  rw [bg.own_label i hbelow hy] at h₁
  refine shifted_position bg hbelow e.time_pos.le hτ hL he hC
    (Triple.scalar_le.mp (shift i p _ hi)).1 h₁ ?_
  intro s hseg
  have hsub := Icc_subset_Icc_left e.time_pos.le hseg
  have hα := bg.own_label i hbelow hsub
  have hh := hv' p T U bg hp h₀ _ (bg.event_below i hbelow hsub) hseg.1
    ((sub_le_sub_right hseg.2 τ).trans hL) i (by rwa [hα])
  rw [hα] at hh
  exact hh

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.position_expansion
