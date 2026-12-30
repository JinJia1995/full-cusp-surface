import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Limits on a shrinking normal interval

Uniform convergence of the derivative and convergence at the central
label imply uniform convergence of the primitive. Keeping the interval
of the scaled variable fixed permits the same argument for the spacing,
the graph and the physical state.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R T : ℝ}

theorem uniform_primitive {F G : ℝ → ℝ → E} {f g : ℝ → E} (hR : 0 < R)
    (hd : ∀ᶠ t in 𝓝[<] T, ∀ s ∈ Icc (-R) R, HasDerivAt (F t) (G t s) s)
    (hl : ∀ s ∈ Icc (-R) R, HasDerivAt f (g s) s)
    (h₀ : Tendsto (fun t => F t 0) (𝓝[<] T) (𝓝 (f 0)))
    (hG : TendstoUniformlyOn G g (𝓝[<] T) (Icc (-R) R)) :
    TendstoUniformlyOn F f (𝓝[<] T) (Icc (-R) R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let B := (ε/2)/R
  have hB : 0 < B := by unfold B; positivity
  filter_upwards [hd, Metric.tendstoUniformlyOn_iff.mp hG B hB,
    Metric.tendsto_nhds.mp h₀ (ε/2) (by positivity)] with t hd' hb he
  intro s hs
  let D := fun u => f u - F t u
  have hD (u : ℝ) (hu : u ∈ Icc (-R) R) :
      HasDerivWithinAt D (g u - G t u) (Icc (-R) R) u :=
    ((hl u hu).sub (hd' u hu)).hasDerivWithinAt
  have hD' (u : ℝ) (hu : u ∈ Icc (-R) R) : ‖g u - G t u‖ ≤ B := by
    rw [← dist_eq_norm]
    exact (hb u hu).le
  have hval := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun u => g u - G t u) hD hD' (show (0:ℝ) ∈ Icc (-R) R from
      ⟨neg_nonpos.mpr hR.le,hR.le⟩) hs
  have hs' : ‖s-0‖ ≤ R := by rw [sub_zero,Real.norm_eq_abs]; exact abs_le.mpr hs
  have h₁ : ‖D s - D 0‖ ≤ ε/2 :=
    (hval.trans (mul_le_mul_of_nonneg_left hs' hB.le)).trans_eq (div_mul_cancel₀ _ hR.ne')
  have h₂ : ‖D 0‖ < ε/2 := by rw [dist_comm, dist_eq_norm] at he; exact he
  rw [dist_eq_norm]
  change ‖D s‖ < ε
  have htri := norm_add_le (D s - D 0) (D 0)
  rw [sub_add_cancel] at htri
  exact htri.trans_lt
    ((add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves ε))

def cuspScale (T t : ℝ) : ℝ := Real.sqrt (T-t)

theorem cuspScale_pos {t : ℝ} (ht : t < T) : 0 < cuspScale T t :=
  Real.sqrt_pos.mpr (sub_pos.mpr ht)

theorem cuspScale_sq {t : ℝ} (ht : t < T) : cuspScale T t ^ 2 = T-t :=
  Real.sq_sqrt (sub_pos.mpr ht).le

theorem cuspScale_zero (T : ℝ) : Tendsto (cuspScale T) (𝓝[<] T) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  simpa only [sub_self, Real.sqrt_zero] using (h.const_sub T).sqrt

theorem shrinking_interval {I : Set ℝ} (hI : I ∈ 𝓝 (0:ℝ)) (_hR : 0 < R) (T : ℝ) :
    ∀ᶠ t in 𝓝[<] T, ∀ s ∈ Icc (-R) R, cuspScale T t*s ∈ I := by
  obtain ⟨δ,hδ,hinc⟩ := Metric.mem_nhds_iff.mp hI
  have hl := (cuspScale_zero T).mul_const R
  rw [zero_mul] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin] with t ht ht'
  intro s hs
  apply hinc
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos (cuspScale_pos ht')]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (cuspScale_pos ht').le).trans_lt ht

omit [NormedSpace ℝ E] in
theorem shrinking_limit {F : ℝ → ℝ → E} {f : ℝ → E}
    (h : TendstoUniformly F f (𝓝[<] T)) (hc : ContinuousAt f 0) (hR : 0 < R) :
    TendstoUniformlyOn (fun t s => F t (cuspScale T t*s)) (fun _ => f 0)
      (𝓝[<] T) (Icc (-R) R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hδ : {s | dist (f 0) (f s) < ε/2} ∈ 𝓝 (0:ℝ) := by
    have hh : Tendsto (fun s => dist (f 0) (f s)) (𝓝 (0:ℝ)) (𝓝 (dist (f 0) (f 0))) := tendsto_const_nhds.dist hc
    exact hh.eventually
      (gt_mem_nhds (by rw [dist_self]; positivity))
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε/2) (by positivity),
    shrinking_interval hδ hR T] with t ht hi
  intro s hs
  exact lt_of_le_of_lt (dist_triangle _ (f (cuspScale T t*s)) _)
    ((add_lt_add (show dist (f 0) (f (cuspScale T t*s)) < ε/2 from hi s hs)
      (ht _)).trans_eq (add_halves ε))

/-! ## Passing to physical space

The cubic is strictly increasing on the real line. For fixed bounded
physical displacements, the intermediate value theorem produces
labels on one bounded interval for all sufficiently late times.
Uniform convergence on that interval then gives the physical limit.
No derivative of the time-dependent inverse is needed. -/

def spacingProfile (a k s : ℝ) := a + k * s^2 / 2
def positionProfile (a k s : ℝ) := a*s + k * s^3 / 6

theorem spacingProfile_pos {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (s : ℝ) :
    0 < spacingProfile a k s := by unfold spacingProfile; positivity

theorem positionProfile_deriv (a k s : ℝ) :
    HasDerivAt (positionProfile a k) (spacingProfile a k s) s := by
  unfold positionProfile spacingProfile
  convert ((hasDerivAt_id' s).const_mul a).add
    ((((hasDerivAt_id' s).pow 3).const_mul k).div_const 6) using 1
  ring

variable {a k : ℝ}

theorem positionProfile_strictMono (ha : 0 < a) (hk : 0 < k) :
    StrictMono (positionProfile a k) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(positionProfile_deriv a k s).deriv]
  exact spacingProfile_pos ha hk s

theorem positionProfile_covers (ha : 0 < a) (hk : 0 < k) (hR : 0 < R) :
    ∃ L > (0:ℝ), positionProfile a k (-L) < -R ∧ R < positionProfile a k L := by
  let L := R/a+1
  have hL : 0 < L := by unfold L; positivity
  have h₁ : R < a*L := by
    unfold L
    rw [mul_add, mul_div_cancel₀ _ ha.ne',mul_one]
    exact lt_add_of_pos_right R ha
  have h₂ : 0 < k*L^3/6 := by positivity
  refine ⟨L,hL,?_,h₁.trans (lt_add_of_pos_right _ h₂)⟩
  unfold positionProfile
  rw [show a*(-L)+k*(-L)^3/6 = -(a*L+k*L^3/6) by ring]
  exact neg_lt_neg (h₁.trans (lt_add_of_pos_right _ h₂))

theorem positionProfile_surjective (ha : 0 < a) (hk : 0 < k) :
    Function.Surjective (positionProfile a k) := by
  intro y
  obtain ⟨L,_,h₁,h₂⟩ := positionProfile_covers ha hk (show 0 < |y|+1 by positivity)
  have hc : Continuous (positionProfile a k) :=
    continuous_iff_continuousAt.mpr fun s => (positionProfile_deriv a k s).continuousAt
  have hy := abs_le.mp (show |y| ≤ |y|+1 by linarith)
  exact intermediate_value_univ (-L) L hc ⟨h₁.le.trans hy.1,hy.2.trans h₂.le⟩

/-- The physical coordinate is the displacement from the central ray
divided by the cube of the scale. Its limiting label is the unique
solution of a s + k s³ / 6 = y. -/
def inversePosition (a k : ℝ) : ℝ → ℝ := Function.invFun (positionProfile a k)

theorem inversePosition_left (ha : 0 < a) (hk : 0 < k) :
    Function.LeftInverse (inversePosition a k) (positionProfile a k) :=
  Function.leftInverse_invFun (positionProfile_strictMono ha hk).injective

theorem inversePosition_right (ha : 0 < a) (hk : 0 < k) :
    Function.RightInverse (inversePosition a k) (positionProfile a k) :=
  Function.rightInverse_invFun (positionProfile_surjective ha hk)

theorem inversePosition_continuous (ha : 0 < a) (hk : 0 < k) :
    Continuous (inversePosition a k) := by
  let e := (positionProfile_strictMono ha hk).orderIsoOfSurjective _
    (positionProfile_surjective ha hk)
  have he : inversePosition a k = e.symm := by
    ext y
    apply e.injective
    exact (inversePosition_right ha hk y).trans (e.apply_symm_apply y).symm
  rw [he]
  exact e.symm.continuous

theorem inversePosition_deriv (ha : 0 < a) (hk : 0 < k) (y : ℝ) :
    HasDerivAt (inversePosition a k)
      (spacingProfile a k (inversePosition a k y))⁻¹ y :=
  HasDerivAt.of_local_left_inverse (inversePosition_continuous ha hk).continuousAt
    (positionProfile_deriv a k _) (spacingProfile_pos ha hk _).ne'
    (Eventually.of_forall (inversePosition_right ha hk))

section
variable {S : Set ℝ} {s : ℝ} {F : ℝ → ℝ → E} {f : ℝ → E} {X : ℝ → ℝ → ℝ}

omit [NormedSpace ℝ E] in
theorem joint_limit (h : TendstoUniformlyOn F f (𝓝[<] T) S) (hf : ContinuousAt f s) :
    Tendsto (fun z : ℝ × ℝ => F z.1 z.2) (𝓝[<] T ×ˢ 𝓝[S] s) (𝓝 (f s)) := by
  have hu : TendstoUniformlyOn (fun z : ℝ × ℝ => F z.1) f (𝓝[<] T ×ˢ 𝓝[S] s) S :=
    fun u hu => tendsto_fst.eventually (h u hu)
  exact hu.tendsto_comp hf.continuousWithinAt tendsto_snd

/-- The positive limiting spacing on the compact interval controls
division uniformly. -/
theorem uniform_inverse_smul {j : ℝ → ℝ} {V : E} (hS : IsCompact S)
    (hX : TendstoUniformlyOn X j (𝓝[<] T) S) (hc : Continuous j)
    (hp : ∀ s : ℝ, 0 < j s) (hF : TendstoUniformlyOn F (fun _ => V) (𝓝[<] T) S) :
    TendstoUniformlyOn (fun t s => (X t s)⁻¹ • F t s) (fun s => (j s)⁻¹ • V)
      (𝓝[<] T) S := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro s _
  have H : Tendsto (fun z : ℝ × ℝ => j z.2) (𝓝[<] T ×ˢ 𝓝[S] s) (𝓝 (j s)) :=
    hc.continuousAt.continuousWithinAt.tendsto.comp tendsto_snd
  have hf := joint_limit hF (continuousAt_const (x := s))
  have hx := joint_limit hX (hc.continuousAt (x := s))
  exact (((H.inv₀ (hp s).ne').smul tendsto_const_nhds).prodMk_nhds
    ((hx.inv₀ (hp s).ne').smul hf)).mono_right (nhds_le_uniformity _)

theorem image_covers (ha : 0 < a) (hk : 0 < k) (hR : 0 < R)
    (hX : ∀ L > 0, TendstoUniformlyOn X (positionProfile a k) (𝓝[<] T) (Icc (-L) L))
    (hc : ∀ L > 0, ∀ᶠ t in 𝓝[<] T, ContinuousOn (X t) (Icc (-L) L)) :
    ∃ L > 0, ∀ᶠ t in 𝓝[<] T, Icc (-R) R ⊆ X t '' Icc (-L) L := by
  obtain ⟨L,hL,h₁,h₂⟩ := positionProfile_covers ha hk hR
  have hle : -L ≤ L := neg_le_self hL.le
  refine ⟨L,hL,?_⟩
  filter_upwards [hc L hL,
    ((hX L hL).tendsto_at (left_mem_Icc.mpr hle)).eventually (gt_mem_nhds h₁),
    ((hX L hL).tendsto_at (right_mem_Icc.mpr hle)).eventually (lt_mem_nhds h₂)]
    with t hct hlt hrt
  exact (Icc_subset_Icc hlt.le hrt.le).trans (intermediate_value_Icc hle hct)

omit [NormedSpace ℝ E] in
/-- Transfer convergence from bounded labels to bounded physical
coordinates. The same interval covers all the requested coordinates
for all sufficiently late times. -/
theorem uniform_image {Y : ℝ → ℝ → E} {g : ℝ → E}
    (ha : 0 < a) (hk : 0 < k) (hR : 0 < R)
    (hX : ∀ L > 0, TendstoUniformlyOn X (positionProfile a k) (𝓝[<] T) (Icc (-L) L))
    (hc : ∀ L > 0, ∀ᶠ t in 𝓝[<] T, ContinuousOn (X t) (Icc (-L) L))
    (hg : Continuous g)
    (hy : ∀ L > 0, TendstoUniformlyOn (fun t s => Y t (X t s))
      (fun s => g (positionProfile a k s)) (𝓝[<] T) (Icc (-L) L)) :
    TendstoUniformlyOn Y g (𝓝[<] T) (Icc (-R) R) := by
  obtain ⟨L,hL,hs⟩ := image_covers ha hk hR hX hc
  have h : TendstoUniformlyOn (fun t s => g (X t s))
      (fun s => g (positionProfile a k s)) (𝓝[<] T) (Icc (-L) L) := by
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro s _
    have hp := (positionProfile_deriv a k s).continuousAt
    have h₁ := (hg.continuousAt.comp hp).continuousWithinAt
      (s := Icc (-L) L)
    exact ((h₁.tendsto.comp tendsto_snd).prodMk_nhds
      (hg.continuousAt.tendsto.comp (joint_limit (hX L hL) hp))).mono_right (nhds_le_uniformity _)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hs,Metric.tendstoUniformlyOn_iff.mp h (ε/2) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp (hy L hL) (ε/2) (by positivity)] with t hst h₁ h₂
  intro y hyt
  obtain ⟨s,hst',rfl⟩ := hst hyt
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (show dist (g (X t s)) (g (positionProfile a k s)) < ε/2 by
      rw [dist_comm]; exact h₁ s hst') (h₂ s hst')).trans_eq (add_halves ε))
end
end MHDFourCusp.MHD.PressureWord.TerminalTrace
