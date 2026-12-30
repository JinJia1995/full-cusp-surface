import MHDFourCusp.LabelDrift
import MHDFourCusp.RegionalSpacing
import MHDFourCusp.LabelExpansion

/-!
# Label derivatives of the long-time expansions

At a fixed entrance time we need a quadratic error for J and cubic
errors for v and the rate Jₜ. The latter errors stay cubic because
the drift is cubic. Integrating the rate on a time interval of length
at most L/ε then costs one power of ε. All bounds are independent of
the regular truncation on which the solution is given.
-/

set_option autoImplicit false
namespace MHDFourCusp.LabelPropagation
open Set Filter Topology MHD MHD.PlaneEquations Mixed
open MHD.Linearized (timingData V₂)
open PlaneRays (Background Entrance X α)
open PlaneFlow (Below)
open Interaction (graph spacing)
open scoped ContDiff
noncomputable section

variable {K : Set State} {i : Family} {U : Field} {x : Scalar}
variable {ε a r t y L C D τ A δ : ℝ}

def dk (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ := deriv^[k] f

/-- The first and second label derivatives, with the same constants
for the two derivative orders. -/
structure Jet (i : Family) (U : Field) (x : Scalar) (a t ε C : ℝ) : Prop where
  wave : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    |label k (amplitude i U x) (t,a) -
      (ε * dk k (deriv (projected i)) a + ε^2 * dk k (V₂ i) a)| ≤ C * ε^3
  rate : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    |label k (time (spacing x)) (t,a) -
      (ε * dk k (timingData i).P a + ε^2 * dk k (timingData i).Q a)| ≤ C * ε^3
  J : ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
    |label k (spacing x) (t,a) - (ε*t * dk k (timingData i).P a +
      ε * dk k (timingData i).B a + ε^2*t * dk k (timingData i).Q a)| ≤ C * ε^2

theorem Jet.first (h : Jet i U x a t ε C) :
    (timingData i).First C ε t a (label 1 (spacing x) (t,a)) :=
  h.J 1 le_rfl (by decide)

theorem Jet.second (h : Jet i U x a t ε C) :
    (timingData i).Second C ε t a (label 2 (spacing x) (t,a)) :=
  h.J 2 (by decide) le_rfl

theorem Jet.mono (h : Jet i U x a t ε C) (he : 0 ≤ ε) (hd : C ≤ D) :
    Jet i U x a t ε D :=
  ⟨fun k hk h₂ => (h.wave k hk h₂).trans (by gcongr),
   fun k hk h₂ => (h.rate k hk h₂).trans (by gcongr),
   fun k hk h₂ => (h.J k hk h₂).trans (by gcongr)⟩

/-- A solution on a different regular truncation has the same entrance
jet if it agrees locally with the first solution. -/
theorem Jet.congr (h : Jet i U x a r ε C) {U' : Field} {x' : Scalar}
    (hu : U =ᶠ[𝓝 (graph x' (r,a))] U') (hx : x =ᶠ[𝓝 (r,a)] x')
    (hs : ContinuousAt x' (r,a)) : Jet i U' x' a r ε C := by
  have hj : spacing x =ᶠ[𝓝 (r,a)] spacing x' :=
    (hx.fderiv (𝕜 := ℝ)).mono fun _ e => DFunLike.congr_fun e _
  have ht : time (spacing x) =ᶠ[𝓝 (r,a)] time (spacing x') :=
    (hj.fderiv (𝕜 := ℝ)).mono fun _ e => DFunLike.congr_fun e _
  have hg : ContinuousAt (graph x') (r,a) := continuousAt_fst.prodMk_nhds hs
  have hw : amplitude i U x =ᶠ[𝓝 (r,a)] amplitude i U' x' := by
    filter_upwards [hx,hj,hg.eventually (hu.and (hu.fderiv (𝕜 := ℝ)))] with z ex ej eu
    have g : graph x z = graph x' z := Prod.ext rfl ex
    unfold amplitude PlaneEquations.wave Interaction.component
    rw [ej,g,eu.1,eu.2]
  constructor
  · intro k hk h₂; rw [←(label_congr k hw).eq_of_nhds]; exact h.wave k hk h₂
  · intro k hk h₂; rw [←(label_congr k ht).eq_of_nhds]; exact h.rate k hk h₂
  · intro k hk h₂; rw [←(label_congr k hj).eq_of_nhds]; exact h.J k hk h₂

private theorem integrate {f : Scalar} {u v : ℝ} {k : ℕ}
    (he : 0 < ε) (hd : 0 ≤ D) (hl : t-r ≤ L/ε)
    (hf : ∀ z ∈ Icc r t, Local f (z,a))
    (h₀ : |label k f (r,a) - (u + r*v)| ≤ C*ε^2)
    (h₁ : ∀ z ∈ Icc r t, |label k (time f) (z,a) - v| ≤ D*ε^3)
    (hy : y ∈ Icc r t) :
    |label k f (y,a) - (u + y*v)| ≤ (C + D*L)*ε^2 := by
  let F := fun z => label k f (z,a) - (u + z*v)
  have hh (z) (hz : z ∈ Icc r t) :
      HasDerivWithinAt F (label k (time f) (z,a) - v) (Icc r t) z := by
    rw [←(commute (hf z hz) k).eq_of_nhds]
    have h₂ := (((hf z hz).labels k).here.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_id' z).prodMk (hasDerivAt_const _ a))
    have h₃ := ((hasDerivAt_id' z).mul_const v).const_add u
    rw [one_mul] at h₃
    exact (h₂.sub h₃).hasDerivWithinAt
  have hv := norm_image_sub_le_of_norm_deriv_le_segment' hh
    (fun z hz => by rw [Real.norm_eq_abs]; exact h₁ z (Ico_subset_Icc_self hz)) y hy
  rw [Real.norm_eq_abs] at hv
  have hs := abs_sub_le (F y) (F r) 0
  rw [sub_zero,sub_zero] at hs
  have ht := (le_div_iff₀ he).mp ((sub_le_sub_right hy.2 r).trans hl)
  refine hs.trans ((add_le_add hv h₀).trans ?_)
  calc
    _ = C*ε^2 + D*((y-r)*ε)*ε^2 := by ring
    _ ≤ C*ε^2 + D*L*ε^2 := by gcongr
    _ = _ := by ring

def cost (C D L : ℝ) := max (D+C) (C+(D+C)*L)

private theorem chain {p q u : ℝ} (hp : |p-q| ≤ D*ε^3) (hq : |q-u| ≤ C*ε^3) :
    |p-u| ≤ (D+C)*ε^3 := by
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hp hq)

theorem Jet.propagate (h : Jet i U x a r ε C) (he : 0 < ε) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hl : t-r ≤ L/ε) (hs : ∀ z ∈ Icc r t, Local (spacing x) (z,a))
    (hD : Drift i U x a r t ε D) (hy : y ∈ Icc r t) :
    Jet i U x a y ε (cost C D L) := by
  have hm : (D+C)*ε^3 ≤ cost C D L * ε^3 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg he.le _)
  have hr (k : ℕ) (hk : 1 ≤ k) (h₂ : k ≤ 2) (z) (hz : z ∈ Icc r t) :=
    chain (hD k h₂ z hz).2 (h.rate k hk h₂)
  refine ⟨fun k hk h₂ => (chain (hD k h₂ y hy).1 (h.wave k hk h₂)).trans hm,
    fun k hk h₂ => (hr k hk h₂ y hy).trans hm,?_⟩
  intro k hk h₂
  have h₀ := h.J k hk h₂
  have aff (s : ℝ) : ε*s * dk k (timingData i).P a + ε * dk k (timingData i).B a +
      ε^2*s * dk k (timingData i).Q a =
      ε * dk k (timingData i).B a + s *
        (ε * dk k (timingData i).P a + ε^2 * dk k (timingData i).Q a) := by ring
  rw [aff] at h₀ ⊢
  exact (integrate he (add_nonneg hd hc) hl hs h₀ (hr k hk h₂) hy).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- The constants are chosen uniformly in the family, label, solution
and endpoint. Only the entry jet remains to be supplied. -/
theorem from_data (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : Entry.radius δ 3 < A) (hl : 0 ≤ L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U b, Background T U b K →
      Entry.Datum T U ε → ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
        ∀ i, |α U i z| ≤ A → ∀ C, 0 ≤ C → Jet i U (X U i) (α U i z) τ ε C →
          ∀ y ∈ Icc τ z.1, Jet i U (X U i) (α U i z) y ε (cost C D L) := by
  obtain ⟨D,hd,h⟩ := drift_from_data hc ho e ha hl
  refine ⟨D,hd,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with ε hu hε T U b bg data z hz hτ hL i hi c h₀ h₁ y hy
  refine h₁.propagate hε h₀ hd hL (fun w hw => ?_) (hu T U b bg data z hz hτ hL i hi) hy
  have hs := ((bg.velocity i).on_ray hz (Icc_subset_Icc_left e.time_pos.le hw)).2
  have hf : Local (X U i) (w,α U i z) := hs.near.mono fun _ he => he.smooth
  exact hf.deriv (0,1)

/-- One common fixed-time solution suffices to supply the entrance jets.
No regularity of the long-time solution in ε is used. -/
theorem regional {F : ℝ → Field} {T₀ : ℝ}
    (hf : Regional.FixedTime F T₀) (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : Entry.radius δ 3 < A) (hl : 0 ≤ L)
    (ht : τ < T₀) (hC : 0 ≤ C)
    (hJ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i a, |a| ≤ A →
      Jet i (Regional.earlyField F ε) (Regional.earlyChart F i ε) a τ ε C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Background T U 1 K →
      Entry.Datum T U ε → ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
        ∀ i, |α U i z| ≤ A → ∀ y ∈ Icc τ z.1, Jet i U (X U i) (α U i z) y ε D := by
  obtain ⟨D,hd,h⟩ := from_data hc ho e ha hl
  refine ⟨max 1 (cost C D L),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  filter_upwards [h,hJ,hf.solution.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with ε hu hj hf₀ hε T U bg data z hz hτ hL i hi y hy
  have hh := Regional.common_entry hf₀.1 hf₀.2 bg data hz e.time_pos ht hτ i
  have hs := ((bg.velocity i).on_ray hz (show τ ∈ Icc 0 z.1 from ⟨e.time_pos.le,hτ⟩)).2
  have hj₀ := (hj i _ hi).congr hh.1 hh.2 hs.smooth.continuousAt
  exact (hu T U 1 bg data z hz hτ hL i hi C hC hj₀ y hy).mono
    (le_of_lt hε) (le_max_right _ _)

end
end MHDFourCusp.LabelPropagation
