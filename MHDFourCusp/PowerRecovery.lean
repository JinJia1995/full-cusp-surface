import MHDFourCusp.GraphAdvance
import MHDFourCusp.PhysicalDerivatives

/-!
# Polynomial loss of regularity on the common graph

Let r = ε^51. A positive spacing J ≥ m r at the point in question
implies that the k-th label derivative of its reciprocal is bounded
by a constant times r^(-k-1). Applying J⁻¹ ∂ₐ once costs two more
powers of r⁻¹. Thus the k-th spatial derivative of every physical
wave costs at most 2k+1 powers.

We then dilate both physical variables by r². The wave derivatives of
the dilated solution are uniformly bounded. The plane equations are
unchanged by this dilation, so the unweighted estimate for the full
Fréchet derivatives applies. Undoing the dilation gives the explicit
bound C ε^(-102 k) at order k. All lower bounds and estimates on the
chart variables are imposed only at the point of evaluation.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.RegularCost
open Set Filter Topology Mixed MHD
open PlaneFlow (Point Below)
open PlaneRays (X α)
open Interaction (graph spacing)
open PlaneEquations (weak amplitude)
open Wall (mhd spatial)
open scoped ContDiff

namespace PowerRecovery

section Jets

variable {S : Type} [Sample S] {r : Weight S} {f g : Obs S} {p d n k : ℕ}

/-- Label derivatives up to order n, with cost r^(p+k) at order k.
The scale r can vary from sample to sample. -/
def Jets (n p : ℕ) (r : Weight S) (f : Obs S) : Prop :=
  ∀ k ≤ n, Box 0 0 (fun s => r s ^ (p+k)) (fun s => label k (f s))

namespace Jets

theorem zero (h : Jets n p r f) : Box 0 0 (fun s => r s ^ p) f :=
  h 0 (Nat.zero_le _)

theorem reg (h : Jets n p r f) (s : S) : Local (f s) (pt s) := h.zero.reg s

theorem restrict (h : Jets n p r f) (hk : k ≤ n) : Jets k p r f :=
  fun l hl => h l (hl.trans hk)

theorem congr (h : Jets n p r f) (he : ∀ s, f s =ᶠ[𝓝 (pt s)] g s) : Jets n p r g :=
  fun k hk => (h k hk).congr (fun s => label_congr k (he s))

theorem drop (h : Jets (n+1) p r f) :
    Jets n (p+1) r (fun s => Commuted.L (f s)) := by
  intro k hk
  have h' := h (k+1) (Nat.succ_le_succ hk)
  simp only [label_succ,show p+(k+1) = p+1+k by omega] at h'
  exact h'

theorem raise (h : Box 0 0 (fun s => r s ^ p) f)
    (hd : Jets n (p+1) r (fun s => Commuted.L (f s))) : Jets (n+1) p r f := by
  rintro (_|k) hk
  · exact h
  · simp only [label_succ,show p+(k+1) = p+1+k by omega]
    exact hd k (Nat.le_of_succ_le_succ hk)

theorem add (hf : Jets n p r f) (hg : Jets n p r g) :
    Jets n p r (fun s z => f s z + g s z) := by
  induction n generalizing p f g with
  | zero =>
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk]
    exact hf.zero.add hg.zero
  | succ n ih =>
    refine raise (hf.zero.add hg.zero) ((ih hf.drop hg.drop).congr ?_)
    intro s
    filter_upwards [show ∀ᶠ z in 𝓝 (pt s), Commuted.Smooth (f s) z from hf.reg s,
      show ∀ᶠ z in 𝓝 (pt s), Commuted.Smooth (g s) z from hg.reg s] with z h k
    unfold Commuted.L Commuted.D
    rw [fderiv_add (h.differentiableAt (by simp)) (k.differentiableAt (by simp))]
    rfl

theorem neg (hf : Jets n p r f) : Jets n p r (fun s z => -f s z) := by
  induction n generalizing p f with
  | zero =>
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk]
    exact hf.zero.neg
  | succ n ih =>
    refine raise hf.zero.neg ((ih hf.drop).congr ?_)
    intro s
    exact Eventually.of_forall fun z => by simp [Commuted.L,Commuted.D]

private theorem base_mul (hf : Jets n p r f) (hg : Jets n d r g) :
    Box 0 0 (fun s => r s ^ (p+d)) (fun s z => f s z * g s z) := by
  simp only [pow_add]
  exact hf.zero.mul hg.zero

/-- Multiplication adds the exponents, at every derivative order. -/
theorem mul (hf : Jets n p r f) (hg : Jets n d r g) :
    Jets n (p+d) r (fun s z => f s z * g s z) := by
  induction n generalizing p d f g with
  | zero =>
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk]
    simpa only [Nat.add_zero,label_zero] using base_mul hf hg
  | succ n ih =>
    apply raise (base_mul hf hg)
    have h₁ := ih (p := p+1) (d := d) hf.drop (hg.restrict (Nat.le_succ _))
    have h₂ := ih (p := p) (d := d+1) (hf.restrict (Nat.le_succ _)) hg.drop
    rw [show p+1+d = p+d+1 by omega] at h₁
    rw [show p+(d+1) = p+d+1 by omega] at h₂
    apply (h₁.add h₂).congr
    intro s
    filter_upwards [show ∀ᶠ z in 𝓝 (pt s), Commuted.Smooth (f s) z from hf.reg s,
      show ∀ᶠ z in 𝓝 (pt s), Commuted.Smooth (g s) z from hg.reg s] with z h k
    unfold Commuted.L Commuted.D
    rw [((h.differentiableAt (by simp)).hasFDerivAt.mul
      (k.differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring


theorem cases (hf : Jets n p r f) (hg : Jets n p r g) {w : Obs S}
    (he : ∀ s, w s =ᶠ[𝓝 (pt s)] f s ∨ w s =ᶠ[𝓝 (pt s)] g s) : Jets n p r w := by
  classical
  let c (s : S) := w s =ᶠ[𝓝 (pt s)] f s
  let u : Obs S := fun s => if c s then f s else g s
  suffices h : Jets n p r u by
    apply h.congr
    intro s
    unfold u
    split
    · exact (show w s =ᶠ[𝓝 (pt s)] f s by assumption).symm
    · exact ((he s).resolve_left (by assumption)).symm
  intro k hk
  obtain ⟨A,ha,hA⟩ := (hf k hk).bound
  obtain ⟨B,hb,hB⟩ := (hg k hk).bound
  have hr := (hf k hk).nonneg
  refine ⟨?_,hr,A+B,add_nonneg ha hb,?_⟩
  · intro s
    unfold u
    split
    · exact (hf k hk).reg s
    · exact (hg k hk).reg s
  · intro s l hl
    unfold u
    split
    · exact (hA s l hl).mono
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) (hr s))
    · exact (hB s l hl).mono
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) (hr s))

end Jets
end Jets

variable {N n k p : ℕ} {C m ε : ℝ}

/-- The lower bound varies with the sample. We keep m fixed, and
record the dependence on ε by the weight (ε^51)⁻¹. -/
structure Chart (N : ℕ) (C m : ℝ) where
  r : ℝ
  pos : 0 < r
  small : r ≤ 1
  strip : Physical.Strip N C (m*r)

namespace Chart
instance : Sample (Chart N C m) where pt s := s.strip.q

def weight (s : Chart N C m) := s.r⁻¹
def J (s : Chart N C m) := s.strip.J
def invJ (s : Chart N C m) (q : Point) := (s.J q)⁻¹
def v (s : Chart N C m) := amplitude s.strip.i s.strip.U s.strip.X
def W (j : Family) (s : Chart N C m) := weak s.strip.i s.strip.U s.strip.X j
def pull (j : Family) (k : ℕ) (s : Chart N C m) := Physical.Strip.pull j k s.strip

theorem weight_ge (s : Chart N C m) : 1 ≤ s.weight := by
  rw [weight,← one_div,one_le_div s.pos]
  exact s.small

theorem one (s : Chart N C m) (k : ℕ) : 1 ≤ s.weight^k := one_le_pow₀ s.weight_ge

theorem lower (s : Chart N C m) (hm : 0 < m) : 0 < s.J (pt s) :=
  (mul_pos hm s.pos).trans_le s.strip.lower

theorem lower_near (s : Chart N C m) (hm : 0 < m) : ∀ᶠ y in 𝓝 (pt s), 0 < s.J y :=
  (s.strip.smooth.deriv (0,1)).here.continuousAt (lt_mem_nhds (s.lower hm))

private theorem of_bound {f : Obs (Chart N C m)} (hc : 0 ≤ C)
    (hr : ∀ s, Local (f s) (pt s))
    (hb : ∀ s k, k ≤ n → |label k (f s) (pt s)| ≤ C) :
    Jets n p weight f := by
  intro k hk
  refine Box.of_bound (fun s => (hr s).labels k)
    (fun s => zero_le_one.trans (s.one _)) hc ?_
  intro s l hl j hj
  rw [Nat.eq_zero_of_le_zero hl,Nat.eq_zero_of_le_zero hj]
  exact (hb s k hk).trans (le_mul_of_one_le_right hc (s.one _))

theorem amplitude_jets (hc : 0 ≤ C) :
    Jets N 0 weight (v (N := N) (C := C) (m := m)) := by
  apply of_bound hc
  · intro s
    exact s.strip.near.mono fun q h => (Commuted.D_smooth (0,1) h.1).mul
      ((Wall.smooth_w mhd s.strip.i h.2).comp q (contDiffAt_fst.prodMk h.1))
  · exact fun s k hk => s.strip.bound hc .amplitude k hk

theorem weak_jets (hc : 0 ≤ C) (j : Family) :
    Jets N 1 weight (W (N := N) (C := C) (m := m) j) := by
  apply of_bound hc
  · intro s
    unfold W
    by_cases hj : j = s.strip.i
    · rw [hj,PlaneEquations.weak_self]
      exact Eventually.of_forall fun _ => contDiffAt_const
    · rw [PlaneEquations.weak_eq hj]
      exact s.strip.pull_smooth j 0
  · exact fun s k hk => s.strip.bound hc (.weak j) k hk

theorem spacing_label (hc : 0 ≤ C) (hn : n+1 ≤ N) :
    Jets n 0 weight (fun s : Chart N C m => Commuted.L s.J) := by
  apply of_bound hc (fun s => (s.strip.smooth.deriv _).deriv _)
  intro s k hk
  change |label k (Commuted.L s.J) (pt s)| ≤ C
  rw [← label_succ]
  exact s.strip.bound hc .spacing _ (by omega)

theorem inverse_base (hm : 0 < m) :
    Box 0 0 (fun s : Chart N C m => weight s ^ 1) invJ := by
  have hr (s : Chart N C m) : Local s.invJ (pt s) := by
    have h : Local s.J (pt s) := s.strip.smooth.deriv _
    exact Filter.Eventually.mono (Filter.Eventually.and h (s.lower_near hm))
      fun _ hz => hz.1.inv hz.2.ne'
  refine Box.of_bound hr (fun s => zero_le_one.trans (s.one _)) (inv_pos.mpr hm).le ?_
  intro s k hk l hl
  rw [Nat.eq_zero_of_le_zero hk,Nat.eq_zero_of_le_zero hl,pow_one]
  change |(s.J (pt s))⁻¹| ≤ m⁻¹*s.r⁻¹
  rw [abs_of_pos (inv_pos.mpr (s.lower hm)),← mul_inv,
    inv_le_inv₀ (s.lower hm) (mul_pos hm s.pos)]
  exact s.strip.lower

/-- The derivative of J⁻¹ is -(J⁻¹)² Jₐ. Since Jₐ has weight zero,
one label derivative increases the exponent by exactly one. -/
theorem inverse_jets (hc : 0 ≤ C) (hm : 0 < m) (hn : n ≤ N) :
    Jets n 1 weight (invJ (N := N) (C := C) (m := m)) := by
  induction n with
  | zero =>
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk]
    exact inverse_base hm
  | succ n ih =>
    have hu := ih (by omega)
    apply Jets.raise (inverse_base hm)
    apply (((hu.mul hu).mul (spacing_label hc hn)).neg).congr
    intro s
    have hr : Local s.J (pt s) := s.strip.smooth.deriv _
    filter_upwards [show ∀ᶠ z in 𝓝 (pt s), Commuted.Smooth s.J z from hr,
      s.lower_near hm] with z hz hp
    have hd := (hasDerivAt_inv hp.ne').comp_hasFDerivAt z
      (hz.differentiableAt (by simp)).hasFDerivAt
    unfold Commuted.L Commuted.D invJ
    rw [show (fun x => (s.J x)⁻¹) = (fun y : ℝ => y⁻¹) ∘ s.J from rfl,hd.fderiv]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,inv_pow]
    ring

theorem pull_zero (hc : 0 ≤ C) (hm : 0 < m) (j : Family) :
    Jets N 1 weight (pull (N := N) (C := C) (m := m) j 0) := by
  apply Jets.cases ((inverse_jets hc hm le_rfl).mul (amplitude_jets hc)) (weak_jets hc j)
  intro s
  by_cases hj : j = s.strip.i
  · left
    filter_upwards [s.lower_near hm] with q hq
    unfold pull Physical.Strip.pull invJ v J Physical.Strip.J amplitude
    change 0 < spacing s.strip.X q at hq
    rw [hj,inv_mul_cancel_left₀ hq.ne']
    rfl
  · right
    unfold W
    rw [PlaneEquations.weak_eq hj]
    exact EventuallyEq.rfl

/-- Each ∂ₓ costs one label derivative and one reciprocal factor. -/
theorem pull_jets (hc : 0 ≤ C) (hm : 0 < m) (j : Family) (hn : k+n ≤ N) :
    Jets n (2*k+1) weight (pull (N := N) (C := C) (m := m) j k) := by
  induction k generalizing n with
  | zero => exact (pull_zero hc hm j).restrict (by omega)
  | succ k ih =>
    have hd := (ih (n := n+1) (by omega)).drop
    have hj := inverse_jets (m := m) hc hm (show n ≤ N by omega)
    rw [show 2*(k+1)+1 = 1+(2*k+1+1) by omega]
    exact (hj.mul hd).congr fun s => s.strip.change (mul_pos hm s.pos) j k

theorem uniform (N : ℕ) (hc : 0 ≤ C) (hm : 0 < m) :
    ∃ D ≥ (0:ℝ), ∀ s : Chart N C m, ∀ j k, k ≤ N →
      |spatial mhd j k s.strip.U (graph s.strip.X s.strip.q)| ≤ D*s.weight^(2*k+1) := by
  let P := fun a : Family × Fin (N+1) => fun D : ℝ =>
    ∀ s : Chart N C m, |spatial mhd a.1 a.2.val s.strip.U (graph s.strip.X s.strip.q)| ≤
      D*s.weight^(2*a.2.val+1)
  have has (a) : ∃ D, 0 ≤ D ∧ P a D := by
    obtain ⟨D,hd,h⟩ := (pull_jets hc hm a.1 (show a.2.val+0 ≤ N by omega)).zero.top
    exact ⟨D,hd,fun s => h s⟩
  obtain ⟨D,hd,h⟩ := finite_bound has (fun a _ _ hle h s => (h s).trans
    (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (s.one _))))
  exact ⟨D,hd,fun s j k hk => h (j,⟨k,by omega⟩) s⟩

end Chart

/-- Outside all strips the mixed estimate already controls the
spatial derivatives. Inside a strip use the characteristic chart. -/
theorem waves (N : ℕ) (hc : 0 ≤ C) (hm : 0 < m) :
    ∃ D ≥ (0:ℝ), ∀ (T : ℝ → ℝ) U b (K : Set State) z (p : ℕ) (A ε r : ℝ),
      PlaneRays.Background T U b K → Below T z → 0 ≤ ε → ε ≤ 1 → 0 < r → r ≤ 1 →
      (Entry.All U N z (C*ε) ∨
        (Mixed.Uniform U N p A ε C z ∧
          ∀ i, |α U i z| ≤ A → m*r ≤ Bootstrap.J (X U) (α U) i z)) →
      ∀ j k, k ≤ N → |spatial mhd j k U z| ≤ D*(r⁻¹)^(2*k+1) := by
  obtain ⟨D,hd,hD⟩ := Chart.uniform N hc hm
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  intro T U b K z p A ε r bg hz he hs hr hr' h j k hk
  have one : 1 ≤ (r⁻¹)^(2*k+1) := by
    apply one_le_pow₀
    rw [← one_div,one_le_div hr]
    exact hr'
  have low : C ≤ (C+D)*(r⁻¹)^(2*k+1) :=
    (le_add_of_nonneg_right hd).trans (le_mul_of_one_le_right (add_nonneg hc hd) one)
  rcases h with h|⟨h,hl⟩
  · exact (h j k hk).trans ((mul_le_of_le_one_right hc hs).trans low)
  by_cases ho : Bootstrap.Exterior (α U) A z
  · exact (h.exterior ho j k hk).trans
      ((mul_le_of_le_one_right hc (pow_le_one₀ he hs)).trans low)
  unfold Bootstrap.Exterior at ho
  push_neg at ho
  obtain ⟨i,hi⟩ := ho
  let q := Bootstrap.q (α U) i z
  have heq : graph (X U i) q = z := bg.event_end i hz
  have reg : Wall.Regular mhd U (graph (X U i) q) := by
    rw [heq]
    exact Entry.regular bg hz
  have hx : Local (X U i) q :=
    ((bg.velocity i).travel hz).near.mono fun _ hv => hv.smooth
  let s : Chart N C m := ⟨r,hr,hr',i,U,X U i,q,ε,p,he,hs,hx,reg,hl i hi.le,h.strip i hi.le⟩
  have hb := hD s j k hk
  change |spatial mhd j k U (graph (X U i) q)| ≤ D*(r⁻¹)^(2*k+1) at hb
  rw [heq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (zero_le_one.trans one))

section Dilation
variable {δ : ℝ} {U : PlaneRays.Profile} {z : Point}

def dilation (h : 0 < δ) : Point ≃L[ℝ] Point where
  toFun x := δ • x
  invFun y := δ⁻¹ • y
  left_inv := inv_smul_smul₀ h.ne'
  right_inv := smul_inv_smul₀ h.ne'
  map_add' := smul_add δ
  map_smul' := by intro c x; exact smul_comm δ c x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

theorem dilation_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (h : 0 < δ) (hf : DifferentiableAt ℝ f (dilation h z)) (v : Point) :
    fderiv ℝ (f ∘ dilation h) z v = δ • fderiv ℝ f (dilation h z) v := by
  rw [fderiv_comp z hf (dilation h).differentiableAt,(dilation h).fderiv,
    ContinuousLinearMap.comp_apply]
  exact (fderiv ℝ f (dilation h z)).map_smul δ v

theorem dilation_norm (h : 0 < δ) (U : PlaneRays.Profile) (z : Point) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (U ∘ dilation h) z‖ = δ^k * ‖iteratedFDeriv ℝ k U (dilation h z)‖ := by
  have eq := (dilation h).iteratedFDerivWithin_comp_right U uniqueDiffOn_univ
    (x := z) (mem_univ _) k
  simp only [preimage_univ,iteratedFDerivWithin_univ] at eq
  have he : iteratedFDeriv ℝ k (U ∘ dilation h) z =
      δ^k • iteratedFDeriv ℝ k U (dilation h z) := by
    rw [eq]
    ext1 v
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have hv := (iteratedFDeriv ℝ k U (dilation h z)).map_smul_univ (fun _ => δ) v
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hv
    exact hv
  rw [he]
  have hn := norm_smul (δ^k) (iteratedFDeriv ℝ k U (dilation h z))
  rw [Real.norm_eq_abs,abs_of_pos (pow_pos h _)] at hn
  exact hn

theorem dilation_wave (h : 0 < δ) (hu : Wall.Regular mhd U (dilation h z)) (j : Family) :
    Wall.w mhd j (U ∘ dilation h) z = δ * Wall.w mhd j U (dilation h z) := by
  unfold Wall.w Interaction.component
  rw [dilation_derivative h (hu.smooth.differentiableAt (by simp)),map_smul,smul_eq_mul]
  rfl

/-- The same dilation of space and time preserves the plane system
and the decomposition in its four columns. -/
theorem dilation_regular (h : 0 < δ) (hu : Wall.Regular mhd U (dilation h z)) :
    Wall.Regular mhd (U ∘ dilation h) z := by
  filter_upwards [((dilation h).continuous.tendsto z).eventually hu.near] with y hy
  have hd := hy.smooth.differentiableAt (by simp)
  refine ⟨hy.mem,hy.smooth.comp y (dilation h).contDiff.contDiffAt,?_,?_⟩
  · rw [dilation_derivative h hd,dilation_derivative h hd,hy.pde,map_smul,smul_neg]
    rfl
  · rw [dilation_derivative h hd,hy.expand,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [dilation_wave h hy,← mul_smul]
    rfl

theorem dilation_spatial (h : 0 < δ) (hu : Wall.Regular mhd U (dilation h z))
    (j : Family) (k : ℕ) :
    spatial mhd j k (U ∘ dilation h) z = δ^(k+1) * spatial mhd j k U (dilation h z) := by
  induction k generalizing z with
  | zero =>
    rw [pow_one]
    exact dilation_wave h hu j
  | succ k ih =>
    have he : spatial mhd j k (U ∘ dilation h) =ᶠ[𝓝 z]
        fun y => δ^(k+1) * (spatial mhd j k U ∘ dilation h) y :=
      (((dilation h).continuous.tendsto z).eventually hu.near).mono fun _ hy => ih hy
    have hd := (Wall.smooth_spatial mhd j k hu).differentiableAt (by simp)
    change fderiv ℝ (spatial mhd j k (U ∘ dilation h)) z (0,1) =
      δ^(k+1+1) * fderiv ℝ (spatial mhd j k U) (dilation h z) (0,1)
    rw [he.fderiv_eq,fderiv_const_mul (hd.comp z (dilation h).differentiableAt),
      ContinuousLinearMap.smul_apply,dilation_derivative h hd,smul_eq_mul,smul_eq_mul,
      pow_succ δ (k+1),mul_assoc]

end Dilation

variable {K : Set State}

/-- Dilation by r² cancels the loss r^(-2 k-1) at every wave order
at once, leaving a factor r. -/
private theorem amplify {D r u : ℝ} (hd : 0 ≤ D) (hr : 0 < r) (hs : r ≤ 1)
    (hu : |u| ≤ D*(r⁻¹)^(2*k+1)) :
    |(r^2)^(k+1)*u| ≤ D := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < (r^2)^(k+1))]
  calc
    _ ≤ (r^2)^(k+1)*(D*(r⁻¹)^(2*k+1)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = D*r := by
      rw [← pow_mul,show 2*(k+1) = 2*k+1+1 by omega,pow_succ r (2*k+1),inv_pow]
      calc
        _ = (D*r)*(r^(2*k+1)*(r^(2*k+1))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (pow_pos hr _).ne',mul_one]
    _ ≤ D := mul_le_of_le_one_right hd hs

theorem recover (N : ℕ) (hk : IsCompact K) (ho : K ⊆ oblique) (hc : 0 ≤ C) :
    ∃ D ≥ (0:ℝ), ∀ (U : PlaneRays.Profile) z (r : ℝ), 0 < r → r ≤ 1 →
      Wall.Regular mhd U z → U z ∈ K →
      (∀ j k, k ≤ N → |spatial mhd j k U z| ≤ C*(r⁻¹)^(2*k+1)) →
      ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k U z‖ ≤ D*((r^2)^k)⁻¹ := by
  obtain ⟨D,hd,est⟩ := Physical.state_derivatives N hk ho hc
  refine ⟨D,hd,?_⟩
  intro U z r hr hs h hz hw k hkn
  have h₂ := pow_pos hr 2
  let y := (dilation h₂).symm z
  have he : dilation h₂ y = z := (dilation h₂).apply_symm_apply z
  have hu : Wall.Regular mhd U (dilation h₂ y) := he.symm ▸ h
  have hz' : (U ∘ dilation h₂) y ∈ K := by rwa [Function.comp_apply,he]
  have hv (j : Family) (l : ℕ) (hl : l ≤ N) :
      |spatial mhd j l (U ∘ dilation h₂) y| ≤ C := by
    rw [dilation_spatial h₂ hu,he]
    exact amplify hc hr hs (hw j l hl)
  have hD := est _ _ (dilation_regular h₂ hu) hz' hv k hkn
  rw [dilation_norm h₂,he] at hD
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀' (pow_pos h₂ _)).mpr hD

/-- Bounds at one point before or after entry, for any positive
spacing scale r ≤ 1. Constants are also uniform in p and A. -/
theorem pointwise (N : ℕ) (hk : IsCompact K) (ho : K ⊆ oblique)
    (hc : 0 ≤ C) (hm : 0 < m) :
    ∃ D > (0:ℝ), ∀ (T : ℝ → ℝ) U b z (p : ℕ) (A ε r : ℝ),
      PlaneRays.Background T U b K → Below T z → 0 ≤ ε → ε ≤ 1 → 0 < r → r ≤ 1 →
      (Entry.All U N z (C*ε) ∨
        (Mixed.Uniform U N p A ε C z ∧
          ∀ i, |α U i z| ≤ A → m*r ≤ Bootstrap.J (X U) (α U) i z)) →
      ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k U z‖ ≤ D*((r^2)^k)⁻¹ := by
  obtain ⟨B,hb,hw⟩ := waves N hc hm
  obtain ⟨D,hd,est⟩ := recover N hk ho hb
  refine ⟨D+1,by positivity,?_⟩
  intro T U b z p A ε r bg hz he hs hr hr' h k hn
  have hh := hw T U b K z p A ε r bg hz he hs hr hr' h
  exact (est U z r hr hr' (Entry.regular bg hz) (bg.states _ hz) hh k hn).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))

end PowerRecovery

variable {K : Set State} {C m : ℝ}

/-- High derivatives on the common regular region. The estimate is
uniform over the upper graphs. At earlier points Enough is vacuous. -/
theorem power_recovery (N : ℕ) (hk : IsCompact K) (ho : K ⊆ oblique)
    (hc : 0 ≤ C) (hm : 0 < m) :
    ∃ D > (0:ℝ), ∀ (ε : ℝ) (T : ℝ → ℝ) U,
      Regional.Estimates T U K N 3 73 18 Regional.horizon ε C →
      ∀ z, Below T z → Regional.Enough U (m*ε^51) z →
      ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k U z‖ ≤ D*(ε^(102*k))⁻¹ := by
  obtain ⟨D,hd,est⟩ := PowerRecovery.pointwise N hk ho hc hm
  refine ⟨D,hd,?_⟩
  intro ε T U h z hz hm' k hn
  have hh := est T U 1 z 3 18 ε (ε^51) h.bg hz h.pos.le h.small (pow_pos h.pos _)
    (pow_le_one₀ h.pos.le h.small)
  have he : ε^(102*k) = ((ε^51)^2)^k := by rw [← pow_mul,← pow_mul,← Nat.mul_assoc]
  rw [he]
  apply hh _ k hn
  rcases le_total z.1 73 with early | late
  · exact Or.inl (h.early z hz early)
  · exact Or.inr ⟨h.late z hz late,hm' late⟩

/-- A single power for a prescribed finite list of derivative orders. -/
theorem power_uniform (N : ℕ) (hk : IsCompact K) (ho : K ⊆ oblique)
    (hc : 0 ≤ C) (hm : 0 < m) :
    ∃ D > (0:ℝ), ∃ P : ℕ, ∀ (ε : ℝ) (T : ℝ → ℝ) U,
      Regional.Estimates T U K N 3 73 18 Regional.horizon ε C →
      ∀ z, Below T z → Regional.Enough U (m*ε^51) z →
      ∀ k ≤ N, ‖iteratedFDeriv ℝ k U z‖ ≤ D*(ε^P)⁻¹ := by
  obtain ⟨D,hd,est⟩ := power_recovery N hk ho hc hm
  refine ⟨D,hd,102*N,?_⟩
  intro ε T U h z hz hm' k hn
  refine (est ε T U h z hz hm' k (Nat.le_succ_of_le hn)).trans
    (mul_le_mul_of_nonneg_left ?_ hd.le)
  rw [inv_le_inv₀ (pow_pos h.pos _) (pow_pos h.pos _)]
  exact pow_le_pow_of_le_one h.pos.le h.small (Nat.mul_le_mul_left _ hn)

end MHDFourCusp.RegularCost
end
