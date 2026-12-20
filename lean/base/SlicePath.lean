import TimePoint
import LowPoint

/-!
# Time integration on the spatial slices of a single field

Fix the spatial label z and differentiate the same spacetime function
along τ ↦ X τ z. The resulting derivative appends a time letter to γ.
Thus the pointwise estimates obtained by spatial embedding apply before
time integration. Their constants are uniform in z, and there is no need
to differentiate a spatial maximum.
-/
namespace Cusp.Time
open Set Chain
open scoped ContDiff NNReal

variable {Ω ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b c A B I L r s : ℝ} {μ : ℝ → ℝ} {e : ι → D} {t : ι}
  {u : D → E} {X : ℝ → Ω → D}

theorem affine_deriv (X₀ : Ω → D) (w : D) (τ : ℝ) (z : Ω) :
    HasDerivAt (fun s => X₀ z + s • w) w τ := by
  simpa only [one_smul] using ((hasDerivAt_id' τ).smul_const w).const_add (X₀ z)

/-- The order of application of directions is encoded by list append. -/
theorem slice_deriv (γ : List ι) (hu : ContDiff ℝ ∞ u) {Y : ℝ → D} {τ : ℝ}
    (hY : HasDerivAt Y (e t) τ) :
    HasDerivAt (fun s => mixed e γ u (Y s)) (mixed e (γ ++ [t]) u (Y τ)) τ := by
  rw [Embedding.mixed_append]
  exact ((Embedding.mixed_smooth e γ hu).differentiable (by simp) (Y τ)).hasFDerivAt
    |>.comp_hasDerivAt τ hY

/-- The derivative bound is required only on the half-open interval. -/
theorem slice_path (γ : List ι) (hu : ContDiff ℝ ∞ u)
    (hX : ∀ τ ∈ Icc a b, ∀ z, HasDerivAt (fun s => X s z) (e t) τ)
    {R : ℝ → ℝ} (hd : ∀ τ ∈ Ico a b, ∀ z, ‖mixed e (γ ++ [t]) u (X τ z)‖ ≤ R τ)
    (z : Ω) :
    ContinuousOn (fun s => mixed e γ u (X s z)) (Icc a b) ∧
      ∀ τ ∈ Ico a b, ∃ d, HasDerivWithinAt (fun s => mixed e γ u (X s z)) d (Ici τ) τ ∧
        ‖d‖ ≤ R τ := by
  have der (τ : ℝ) (hτ : τ ∈ Icc a b) := slice_deriv (e := e) (t := t) γ hu (hX τ hτ z)
  exact ⟨fun τ hτ => (der τ hτ).continuousAt.continuousWithinAt,
    fun τ hτ => ⟨_, (der τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt, hd τ hτ z⟩⟩

/-- The singular contribution to the first estimate of (point). -/
theorem Clock.slice_initial (w : Clock μ a b c) (γ : List ι) (hu : ContDiff ℝ ∞ u)
    (hX : ∀ τ ∈ Icc a b, ∀ z, HasDerivAt (fun s => X s z) (e t) τ)
    (hA : 0 ≤ A) (hd : ∀ τ ∈ Ico a b, ∀ z,
      ‖mixed e (γ ++ [t]) u (X τ z)‖ ≤ A * μ τ ^ (-(1 : ℝ)/2))
    (hi : ∀ z, ‖mixed e γ u (X a z)‖ ≤ I) :
    ∀ τ ∈ Icc a b, ∀ z, ‖mixed e γ u (X τ z)‖ ≤ I + 2*A/c := by
  intro τ hτ z
  obtain ⟨hc,hder⟩ := slice_path (R := fun s => A * μ s ^ (-(1 : ℝ)/2)) γ hu hX hd z
  exact w.point_initial hA hc hder (hi z) hτ

/-- One-sided control of the spacing drop suffices on a given interval. -/
theorem Clock.slice_drop (w : Clock μ a b c) (γ : List ι) (hu : ContDiff ℝ ∞ u)
    (hX : ∀ τ ∈ Icc a b, ∀ z, HasDerivAt (fun s => X s z) (e t) τ)
    (hA : 0 ≤ A) (hd : ∀ τ ∈ Ico a b, ∀ z,
      ‖mixed e (γ ++ [t]) u (X τ z)‖ ≤ A * μ τ ^ (-(1 : ℝ)/2))
    (har : a ≤ r) (hrs : r ≤ s) (hsb : s ≤ b) (hdrop : μ r - μ s ≤ L * (s-r)) :
    ∀ z, ‖mixed e γ u (X s z) - mixed e γ u (X r z)‖ ≤
      (2*A/c) * Real.sqrt (L * (s-r)) := by
  intro z
  obtain ⟨hc,hder⟩ := slice_path (R := fun τ => A * μ τ ^ (-(1 : ℝ)/2)) γ hu hX hd z
  exact w.point_holder hA hc hder har hrs hsb hdrop

/-- Uniform one-half Hölder continuity in time for every spatial label. -/
theorem Clock.slice_holder (w : Clock μ a b c) (γ : List ι) (hu : ContDiff ℝ ∞ u)
    (hX : ∀ τ ∈ Icc a b, ∀ z, HasDerivAt (fun s => X s z) (e t) τ)
    (hA : 0 ≤ A) (hd : ∀ τ ∈ Ico a b, ∀ z,
      ‖mixed e (γ ++ [t]) u (X τ z)‖ ≤ A * μ τ ^ (-(1 : ℝ)/2))
    {K : ℝ≥0} (hl : LipschitzOnWith K μ (Icc a b)) :
    ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ z,
      ‖mixed e γ u (X s z) - mixed e γ u (X r z)‖ ≤
        (2*A/c) * Real.sqrt (K * |s-r|) := by
  intro r hr s hs z
  obtain ⟨hc,hder⟩ := slice_path (R := fun τ => A * μ τ ^ (-(1 : ℝ)/2)) γ hu hX hd z
  exact w.point_lipschitz hA hc hder hl hr hs

/-- The unweighted fields have a uniform derivative bound. -/
theorem slice_linear (γ : List ι) (hu : ContDiff ℝ ∞ u)
    (hX : ∀ τ ∈ Icc a b, ∀ z, HasDerivAt (fun s => X s z) (e t) τ)
    (hd : ∀ τ ∈ Ico a b, ∀ z, ‖mixed e (γ ++ [t]) u (X τ z)‖ ≤ B) :
    ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ z,
      ‖mixed e γ u (X s z) - mixed e γ u (X r z)‖ ≤ B * |s-r| := by
  intro r hr s hs z
  have der (τ : ℝ) (hτ : τ ∈ Icc a b) := slice_deriv (e := e) (t := t) γ hu (hX τ hτ z)
  have hc : ContinuousOn (fun τ => mixed e γ u (X τ z)) (Icc a b) :=
    fun τ hτ => (der τ hτ).continuousAt.continuousWithinAt
  have aux (p q : ℝ) (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
      ‖mixed e γ u (X q z) - mixed e γ u (X p z)‖ ≤ B * |q-p| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
    exact norm_image_sub_le_of_norm_deriv_right_le_segment
      (f' := fun τ => mixed e (γ ++ [t]) u (X τ z))
      (hc.mono (Icc_subset_Icc hp hq))
      (fun τ hτ => (der τ ⟨hp.trans hτ.1,hτ.2.le.trans hq⟩).hasDerivWithinAt)
      (fun τ hτ => hd τ ⟨hp.trans hτ.1,hτ.2.trans_le hq⟩ z) q (right_mem_Icc.mpr hpq)
  rcases le_total r s with hrs | hsr
  · exact aux r s hr.1 hrs hs.2
  · rw [norm_sub_rev, abs_sub_comm]
    exact aux s r hs.1 hsr hr.2

/-- The two groups of fields may take values in different spaces.
Only the second group incurs a half-power loss. -/
theorem Clock.slice_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : D → F} (w : Clock μ a b c) (γ : List ι) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hX : ∀ τ ∈ Icc a b, ∀ z, HasDerivAt (fun s => X s z) (e t) τ)
    (hA : 0 ≤ A) (du : ∀ τ ∈ Ico a b, ∀ z, ‖mixed e (γ ++ [t]) u (X τ z)‖ ≤ B)
    (dv : ∀ τ ∈ Ico a b, ∀ z,
      ‖mixed e (γ ++ [t]) v (X τ z)‖ ≤ A * μ τ ^ (-(1 : ℝ)/2))
    {K : ℝ≥0} (hl : LipschitzOnWith K μ (Icc a b)) :
    ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ z,
      ‖mixed e γ u (X s z) - mixed e γ u (X r z)‖ +
      ‖mixed e γ v (X s z) - mixed e γ v (X r z)‖ ≤
        B * |s-r| + (2*A/c) * Real.sqrt (K * |s-r|) := by
  intro r hr s hs z
  exact add_le_add (slice_linear γ hu hX du r hr s hs z)
    (w.slice_holder γ hv hX hA dv hl r hr s hs z)

end Cusp.Time
