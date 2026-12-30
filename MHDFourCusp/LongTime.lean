import MHDFourCusp.CoefficientSmooth
import MHDFourCusp.StrongBootstrap

/-!
# Propagation of the four entry expansions

We compare the two rates with their values at the end of the interaction
interval. The variation of the longitudinal speed is quadratic. For the
spacing rate the variation of the genuine nonlinearity is multiplied by
the small amplitude, and the remaining weak waves are already cubic.
This gives the cubic error before integrating in time. Only the original
bounds on the undifferentiated waves are used on the open part of a ray.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.Linearized.LongTime
open Set Filter Topology Interaction PlaneEquations
open scoped ContDiff
open StrongEstimate (along_label sum_bound)

variable {K : Set State} {U : Field} {X : Scalar} {i : Family}
variable {a r t y C D L H G R ε b M : ℝ}

/-- The five errors use the concrete functions of the shared datum. We
retain the speed error for the subsequent integration of the position. -/
structure Expansion (i : Family) (U : Field) (X : Scalar) (a t ε C : ℝ) : Prop where
  state : ‖pulled U X (t,a) - (rest + ε • (projected i a • column i rest))‖ ≤ C*ε^2
  wave : |amplitude i U X (t,a) - (ε * deriv (projected i) a + ε^2 * V₂ i a)| ≤ C*ε^3
  rate : |fderiv ℝ (spacing X) (t,a) (1,0) -
      (ε * (timingData i).P a + ε^2 * Q i a)| ≤ C*ε^3
  speed : |eigenvalue i (pulled U X (t,a)) - (i.c + ε * (timingData i).V a)| ≤ C*ε^2
  J : (timingData i).Spacing C ε t a (spacing X (t,a))
  position : (timingData i).Position C ε t a (X (t,a))

theorem Expansion.mono (h : Expansion i U X a t ε C) (he : 0 ≤ ε) (hC : C ≤ D) :
    Expansion i U X a t ε D :=
  ⟨h.state.trans (by gcongr), h.wave.trans (by gcongr), h.rate.trans (by gcongr),
   h.speed.trans (by gcongr), h.J.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _)),
   h.position.trans (mul_le_mul_of_nonneg_right hC he)⟩

section Entry
open Scaled

variable {F : ℝ → Field} {Y : ℝ → Scalar} {Z : Family → ℝ → Scalar}
variable {T : ℝ}

private theorem speed_entry (h : Slab F Y i T) {S : Set ℝ} (hc : IsCompact S)
    (hr : r ∈ Ico 0 T) (ha : ∀ a ∈ S, |a| + 1 ≤ r) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a ∈ S,
      |eigenvalue i (pulled (Scaled.physical ε ∘ F ε) (Y ε) (r,a)) -
        (i.c + ε * (timingData i).V a)| ≤ C*ε^2 := by
  let G := fun p : ℝ × ℝ => graph (Y p.1) (r,p.2)
  let A := fun p : ℝ × ℝ => Scaled.physical p.1 (F p.1 (G p))
  have h₀ (a : ℝ) : A (0,a) = rest := by simp [A,Scaled.physical]
  have hf (a : ℝ) : ContDiffAt ℝ 2 (eigenvalue i ∘ A) (0,a) := by
    have hg : ContDiffAt ℝ 3 G (0,a) := by
      have hy := (h.chart (r,a) hr).comp (f := fun p : ℝ × ℝ => (p.1,r,p.2)) (0,a)
        (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
      exact contDiffAt_const.prodMk hy
    have hu := (h.field (G (0,a)) hr).comp (f := fun p => (p.1,G p)) (0,a)
      (contDiffAt_fst.prodMk hg)
    have hs : ContDiffAt ℝ 3 A (0,a) := contDiffAt_const.add (contDiffAt_fst.smul hu)
    have ho : A (0,a) ∈ oblique := by rw [h₀]; exact rest_oblique
    exact ((eigenvalue_smooth i ho).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).comp
      (0,a) (hs.of_le (by decide))
  have hd (a) (h₁ : a ∈ S) :
      HasDerivAt (fun ε => (eigenvalue i ∘ A) (ε,a)) ((timingData i).V a) 0 := by
    have ho : A (0,a) ∈ oblique := by rw [h₀]; exact rest_oblique
    have hs := ((eigenvalue_smooth i ho).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun ε => A (ε,a)) 0 (h.state_coefficient hr (ha a h₁))
    rw [h₀, map_smul, smul_eq_mul, mul_comm] at hs
    exact hs
  obtain ⟨C,hC,hb⟩ := Slab.quadratic hc (d := (timingData i).V) (fun a _ => hf a) hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with ε he
  intro a h₁
  have hb' := he a h₁
  rw [Function.comp_apply, Function.comp_apply, h₀, eigenvalue_rest, Real.norm_eq_abs,
    smul_eq_mul] at hb'
  exact hb'

private theorem position_entry (h : Slab F Y i T) {S : Set ℝ} (hc : IsCompact S)
    (hr : r ∈ Ico 0 T) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a ∈ S,
      (timingData i).Position C ε r a (Y ε (r,a)) := by
  let f := fun p : ℝ × ℝ => Y p.1 (r,p.2)
  let d := fun a => fderiv ℝ f (0,a) (1,0)
  have hf (a) : ContDiffAt ℝ 2 f (0,a) :=
    ((h.chart (r,a) hr).comp (f := fun p : ℝ × ℝ => (p.1,r,p.2)) (0,a)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))).of_le (by decide)
  have hd (a) : HasDerivAt (fun ε => f (ε,a)) (d a) 0 :=
    ((hf a).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      (f := fun ε => (ε,a)) _ ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have hc' : ContinuousOn (fun a => d a - r * (timingData i).V a) S := by
    intro a _
    have hs := (((hf a).fderiv_right (m := 1) (by decide)).clm_apply
      (contDiffAt_const (c := ((1:ℝ),(0:ℝ))))).continuousAt
    have hc₁ : ContinuousAt d a := hs.comp (f := fun x => ((0:ℝ),x))
      (continuousAt_const.prodMk continuousAt_id)
    exact (hc₁.sub (continuousAt_const.mul
      (timingData i).smoothV.continuous.continuousAt)).continuousWithinAt
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hc'
  obtain ⟨C,hC,hb⟩ := Slab.quadratic hc (d := d) (fun a _ => hf a) (fun a _ => hd a)
  refine ⟨C+|A|,by positivity,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
      with ε he hε h₁
  intro a h₂
  have hp : 0 < ε := hε
  have he' := he a h₂
  have hz : f (0,a) = a + i.c*r := h.zero_position hr a
  rw [Real.norm_eq_abs, hz, smul_eq_mul] at he'
  have hA' := (hA a h₂).trans (le_abs_self A)
  rw [Real.norm_eq_abs] at hA'
  rw [Localization.Profile.Position, timingData_c]
  refine (abs_sub_le _ (a + i.c*r + ε*d a) _).trans ?_
  rw [show a + i.c*r + ε*d a - (a + i.c*r + ε*r*(timingData i).V a) =
      ε * (d a - r*(timingData i).V a) by ring, abs_mul, abs_of_pos hp]
  exact (add_le_add he' (mul_le_mul_of_nonneg_left hA' hp.le)).trans (by
    nlinarith [mul_le_mul_of_nonneg_left (show ε^2 ≤ ε by nlinarith [h₁.le]) hC.le])

/-- Uniform entry into the long-time comparison, including the velocity
and the order-two term in the affine approximation of the spacing. -/
theorem entry (h : ∀ j, Slab F (Z j) j T) (i : Family)
    {S : Set ℝ} (hc : IsCompact S) (hr : r ∈ Ico 0 T) (ha : ∀ a ∈ S, |a| + 9 ≤ r) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a ∈ S,
      Expansion i (Scaled.physical ε ∘ F ε) (Z i ε) a r ε C := by
  obtain ⟨C₁,h₁,hb⟩ := Slab.entry_estimates h i (isCompact_singleton.prod hc)
    (fun q hq => (show q.1 = r from hq.1).symm ▸ hr.2)
    (fun q hq => (show q.1 = r from hq.1).symm ▸ ha q.2 hq.2)
  obtain ⟨C₂,h₂,hv⟩ := speed_entry (h i) hc hr (fun a h₀ => by linarith [ha a h₀])
  obtain ⟨C₃,h₃,hx⟩ := position_entry (h i) hc hr
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (Q_smooth i).continuous.continuousOn
  let C := C₁ + C₂ + C₃ + |r| * |D|
  have h₀ : 0 ≤ |r| * |D| := by positivity
  have hc₁ : C₁ ≤ C := by unfold C; linarith
  have hc₂ : C₂ ≤ C := by unfold C; linarith
  have hc₃ : C₃ ≤ C := by unfold C; linarith
  refine ⟨C,h₁.trans_le hc₁,?_⟩
  filter_upwards [hb,hv,hx,self_mem_nhdsWithin] with ε hε hvel hpos he
  intro a hS
  have hp : 0 < ε := he
  obtain ⟨hU,hJ,hV,hR⟩ := hε (r,a) ⟨rfl,hS⟩
  refine ⟨hU.trans (mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _)),
    hV.trans (mul_le_mul_of_nonneg_right hc₁ (by positivity)),
    hR.trans (mul_le_mul_of_nonneg_right hc₁ (by positivity)),
    (hvel a hS).trans (mul_le_mul_of_nonneg_right hc₂ (sq_nonneg _)), ?_,
    (hpos a hS).trans (mul_le_mul_of_nonneg_right hc₃ hp.le)⟩
  have hQ := (hD a hS).trans (le_abs_self D)
  rw [Real.norm_eq_abs] at hQ
  change |spacing (Z i ε) (r,a) - (1 + ε * (r * compression rest profile i a + B i a))| ≤ _ at hJ
  rw [show 1 + ε * (r * compression rest profile i a + B i a) =
    1 + ε*r*compression rest profile i a + ε*B i a by ring] at hJ
  change |spacing (Z i ε) (r,a) - (1 + ε*r*compression rest profile i a + ε*B i a +
    ε^2*r*Q i a)| ≤ C*ε^2
  rw [← sub_sub]
  refine (abs_sub _ _).trans ((add_le_add hJ (show |ε^2*r*Q i a| ≤ |r| * |D| * ε^2 from ?_)).trans ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact (mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ ε^2 * |r|)).trans_eq (by ring)
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (sq_nonneg _)

end Entry

/-- A regular piece of one characteristic. Bounds are imposed only on
the half-open time interval. In particular the endpoint estimates below
do not require a quantitative lower bound for the spacing. -/
structure Ray (i : Family) (U : Field) (X : Scalar) (a r t b ε : ℝ)
    (K : Set State) (M L : ℝ) : Prop where
  order : r ≤ t
  length : t - r ≤ L/ε
  pos : 0 < ε
  small : ε ≤ 1
  sol : ∀ s ∈ Icc r t, SolutionAt b U (graph X (s,a))
  ray : ∀ s ∈ Icc r t, CharacteristicAt i U X (s,a)
  smoothU : ∀ s ∈ Icc r t, ContDiffAt ℝ ∞ U (graph X (s,a))
  smoothX : ∀ s ∈ Icc r t, ContDiffAt ℝ ∞ X (s,a)
  states : ∀ s ∈ Ico r t, pulled U X (s,a) ∈ K
  past : ∀ s ∈ Ico r t, WeakEstimate.RawStrip i U X (s,a) 0 3 M ε

theorem Ray.of_principal {N p : ℕ} {h I : ℝ}
    (q : StrongEstimate.Principal i U X a r t h b K N p I M L ε)
    (hp : 3 ≤ p) (hM : 0 ≤ M) (he : 0 < ε) (hs : ε ≤ 1) :
    Ray i U X a r t b ε K M L := by
  refine ⟨q.order,q.length,he,hs,q.sol,q.ray,q.smoothU,q.smoothX,q.states,?_⟩
  intro s hy
  have hw := q.past s hy
  refine ⟨hw.J0, hw.v0, ?_⟩
  intro j hj m hm
  exact (hw.W0 j hj m (hm.trans (Nat.zero_le _))).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le hs hp) hM)

/-- The constants below can be chosen once for all four families. -/
structure Bounds (K : Set State) (M H G R : ℝ) : Prop where
  raw : 0 ≤ M
  upper : M ≤ H
  coeff : StrongEstimate.Coeff K G
  pure : ∀ d : PureTime.Input K 0 M, PureTime.Pure d H
  nonneg : 0 ≤ R
  speed : ∀ (d : PureTime.Input K 0 M) i, PureTime.Coeff d 1 (eigenvalue i) R

theorem bounds (hc : IsCompact K) (ho : K ⊆ oblique) (hM : 0 ≤ M) :
    ∃ H G R, Bounds K M H G R := by
  obtain ⟨G,hG⟩ := StrongEstimate.compact_coeff hc ho
  obtain ⟨H,hH,hu⟩ := PureTime.uniform hc ho hM 0
  obtain ⟨R,hR,hv⟩ := PureTime.finite_coeff (K := K) (N := 0) (n := 1) (B := M)
    (a := eigenvalue) (fun i => PureTime.coefficient hc ho hM le_rfl
      (fun _ h => eigenvalue_smooth i h))
  exact ⟨H,G,R,hM,hH,hG,hu,hR,hv⟩

namespace Ray

variable (q : Ray i U X a r t b ε K M L) (h : Bounds K M H G R)
include q

def input (hy : y ∈ Ico r t) : PureTime.Input K 0 M :=
  (q.past y hy).input q.pos.le q.small (by decide)
    (q.sol y (Ico_subset_Icc_self hy)) (q.ray y (Ico_subset_Icc_self hy))
    (q.smoothU y (Ico_subset_Icc_self hy)) (q.smoothX y (Ico_subset_Icc_self hy))
    (q.states y hy)

theorem duration (hy : y ∈ Icc r t) : ε * (y-r) ≤ L := by
  rw [mul_comm]
  exact (le_div_iff₀ q.pos).mp ((sub_le_sub_right hy.2 r).trans q.length)

theorem state_diff (hy : y ∈ Icc r t) : DifferentiableAt ℝ (pulled U X) (y,a) :=
  (q.sol _ hy).diff.comp _ (graph_hasFDerivAt (q.ray _ hy).diff).differentiableAt

theorem v_diff (hy : y ∈ Icc r t) : DifferentiableAt ℝ (amplitude i U X) (y,a) := by
  have hu := q.sol y hy
  exact (spacing_differentiable (q.ray y hy).smooth).mul
    ((component_differentiable hu.smooth (hu.row_diff i) (0,1)).comp _
      (graph_hasFDerivAt (q.ray y hy).diff).differentiableAt)

include h

theorem state_change (hy : y ∈ Icc r t) :
    ‖pulled U X (y,a) - pulled U X (r,a)‖ ≤ StrongEstimate.total G * M * L * ε^2 := by
  have hb (z : ℝ) (hz : z ∈ Ico r t) :
      ‖fderiv ℝ (pulled U X) (z,a) (1,0)‖ ≤ StrongEstimate.total G * (M * ε^3) := by
    let d := q.input hz
    rw [((q.ray _ (Ico_subset_Icc_self hz)).state (q.sol _ (Ico_subset_Icc_self hz))).1]
    have hh := sum_bound (r := fun j => StrongEstimate.factor i j (pulled U X (z,a)))
      (w := fun j => weak i U X j (z,a)) (h.coeff.state _ d.state i)
      (fun j => (d.waves h.raw le_rfl j).bound 0 (Nat.zero_le _))
    simpa only [StrongEstimate.factor,smul_smul,mul_comm (weak _ _ _ _ _)] using hh
  refine (along_label (fun _ => q.state_diff) hb hy).trans ?_
  have hG := h.coeff.total_nonneg
  have hM := h.raw
  calc
    _ = StrongEstimate.total G * M * (ε * (y-r)) * ε^2 := by ring
    _ ≤ _ := by gcongr; exact q.duration hy

theorem amplitude_change (hy : y ∈ Icc r t) :
    |amplitude i U X (y,a) - amplitude i U X (r,a)| ≤ H*L*ε^3 := by
  have hb (z : ℝ) (hz : z ∈ Ico r t) :
      ‖fderiv ℝ (amplitude i U X) (z,a) (1,0)‖ ≤ H*(ε*ε^3) := by
    rw [Real.norm_eq_abs]
    exact ((h.pure (q.input hz)).orders (m := 1) le_rfl le_rfl).2.2
  have hd := along_label (fun _ => q.v_diff) hb hy
  rw [Real.norm_eq_abs] at hd
  have hH := h.raw.trans h.upper
  have he := q.pos
  refine hd.trans ?_
  calc
    _ = H * (ε * (y-r)) * ε^3 := by ring
    _ ≤ _ := by gcongr; exact q.duration hy

omit h in
theorem coeff_change {f : State → ℝ} (hf : PureTime.SmoothState f) (hC : 0 ≤ C)
    (hc : ∀ d : PureTime.Input K 0 M, PureTime.Coeff d 1 f C) (hy : y ∈ Icc r t) :
    |f (pulled U X (y,a)) - f (pulled U X (r,a))| ≤ C*L*ε^2 := by
  have hd (z : ℝ) (hz : z ∈ Icc r t) : DifferentiableAt ℝ (f ∘ pulled U X) (z,a) :=
    ((hf (pulled U X (z,a)) (q.sol _ hz).admissible).differentiableAt (by simp)).comp (z,a) (q.state_diff hz)
  have hb (z : ℝ) (hz : z ∈ Ico r t) :
      ‖fderiv ℝ (f ∘ pulled U X) (z,a) (1,0)‖ ≤ C * ε^3 := by
    rw [Real.norm_eq_abs]
    exact (hc (q.input hz)).positive 1 le_rfl le_rfl
  have he := along_label hd hb hy
  rw [Real.norm_eq_abs] at he
  refine he.trans ?_
  calc
    _ = C * (ε * (y-r)) * ε^2 := by ring
    _ ≤ _ := by gcongr; exact q.duration hy

theorem speed_change (hy : y ∈ Icc r t) :
    |eigenvalue i (pulled U X (y,a)) - eigenvalue i (pulled U X (r,a))| ≤ R*L*ε^2 :=
  q.coeff_change (fun _ hu => eigenvalue_smooth i hu) h.nonneg (fun d => h.speed d i) hy

theorem genuine_change (hy : y ∈ Icc r t) :
    |genuine i (pulled U X (y,a)) - genuine i (pulled U X (r,a))| ≤ H*L*ε^2 :=
  q.coeff_change (fun _ hu => speedDerivative_smooth i i hu) (h.raw.trans h.upper)
    (fun d => (h.pure d).coeff (.speed i i)) hy

/-- Cubic error from the off-diagonal terms in the exact spacing equation. -/
theorem tail (hy : y ∈ Ico r t) :
    |fderiv ℝ (spacing X) (y,a) (1,0) -
      genuine i (pulled U X (y,a)) * amplitude i U X (y,a)| ≤
        M * StrongEstimate.total G * M * ε^3 := by
  let d := q.input hy
  have hw := sum_bound (r := fun j => speedDerivative i (pulled U X (y,a)) j)
    (w := fun j => weak i U X j (y,a))
    (fun j => by rw [Real.norm_eq_abs]; exact h.coeff.speed _ d.state i j)
    (fun j => (d.waves h.raw le_rfl j).bound 0 (Nat.zero_le _))
  simp only [smul_eq_mul, Real.norm_eq_abs, mul_comm (weak _ _ _ _ _)] at hw
  rw [show d.η = ε^3 from rfl] at hw
  rw [(q.ray _ (Ico_subset_Icc_self hy)).spacing_eq (q.sol _ (Ico_subset_Icc_self hy)),
    add_sub_cancel_left, abs_mul]
  exact (mul_le_mul (q.past _ hy).J0 hw (abs_nonneg _) h.raw).trans_eq (by ring)

/-- Compare g(y) v(y) to g(r) v(r), paying one factor ε with the
amplitude and the other two with the variation of the coefficient. -/
theorem principal_change (hy : y ∈ Ico r t) :
    |genuine i (pulled U X (y,a)) * amplitude i U X (y,a) -
      genuine i (pulled U X (r,a)) * amplitude i U X (r,a)| ≤
        (G*H*L + H*L*M) * ε^3 := by
  have h₀ : r ∈ Ico r t := ⟨le_rfl,hy.1.trans_lt hy.2⟩
  have hg : |genuine i (pulled U X (y,a))| ≤ G := h.coeff.speed _ (q.states _ hy) i i
  have hv := (q.past _ h₀).v0
  have h₁ := q.amplitude_change h (Ico_subset_Icc_self hy)
  have h₂ := q.genuine_change h (Ico_subset_Icc_self hy)
  have hM := h.raw
  have hH := hM.trans h.upper
  have hL := (mul_nonneg q.pos.le (sub_nonneg.mpr hy.1)).trans (q.duration (Ico_subset_Icc_self hy))
  refine (abs_sub_le _ (genuine i (pulled U X (y,a)) * amplitude i U X (r,a)) _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hg h₁ (abs_nonneg _) h.coeff.nonneg)
    (mul_le_mul h₂ hv (abs_nonneg _) (by positivity))).trans_eq (by ring)

def rateCost (G H M L : ℝ) :=
  2 * (M * StrongEstimate.total G * M) + G*H*L + H*L*M

theorem rate_change (hy : y ∈ Ico r t) :
    |fderiv ℝ (spacing X) (y,a) (1,0) - fderiv ℝ (spacing X) (r,a) (1,0)| ≤
      rateCost G H M L * ε^3 := by
  have h₀ : r ∈ Ico r t := ⟨le_rfl,hy.1.trans_lt hy.2⟩
  have hr := q.tail h h₀
  rw [abs_sub_comm] at hr
  refine (abs_sub_le _ (genuine i (pulled U X (y,a)) * amplitude i U X (y,a)) _).trans ?_
  refine (add_le_add (q.tail h hy)
    ((abs_sub_le _ (genuine i (pulled U X (r,a)) * amplitude i U X (r,a)) _).trans
      (add_le_add (q.principal_change h hy) hr))).trans_eq ?_
  unfold rateCost
  ring

theorem rate_change_closed (hy : y ∈ Icc r t) :
    |fderiv ℝ (spacing X) (y,a) (1,0) - fderiv ℝ (spacing X) (r,a) (1,0)| ≤
      rateCost G H M L * ε^3 := by
  rcases q.order.eq_or_lt with hr | hr
  · obtain rfl := le_antisymm hy.2 (hr ▸ hy.1)
    have he := q.pos
    have hM := h.raw
    have hG := h.coeff.nonneg
    have hG' := h.coeff.total_nonneg
    have hH := hM.trans h.upper
    have hL : 0 ≤ L := by simpa [hr] using q.duration hy
    rw [hr, sub_self, abs_zero, rateCost]
    positivity
  have hm : y ∈ closure (Ico r t) := by rw [closure_Ico hr.ne]; exact hy
  have hj : ContDiffAt ℝ 1 (spacing X) (y,a) :=
    ((q.ray _ hy).smooth.fderiv_right (by decide)).clm_apply contDiffAt_const
  have hc : ContinuousAt (fun u => fderiv ℝ (spacing X) (u,a) (1,0)) y :=
    (((hj.fderiv_right (m := 0) (by decide)).clm_apply
      (contDiffAt_const (c := ((1:ℝ),(0:ℝ))))).continuousAt.comp
        (f := fun u => (u,a)) (continuousAt_id.prodMk continuousAt_const))
  apply le_of_not_gt
  intro hf
  have hh := (hc.sub (continuousAt_const (y := fderiv ℝ (spacing X) (r,a) (1,0)))).abs
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hm _ (hh.tendsto.eventually (lt_mem_nhds hf))
  exact (not_lt.mpr (q.rate_change h hz')) hz

variable (e : Expansion i U X a r ε C)
include e

theorem rate_estimate (hy : y ∈ Icc r t) :
    |fderiv ℝ (spacing X) (y,a) (1,0) - (ε * (timingData i).P a + ε^2 * Q i a)| ≤
      (rateCost G H M L + C) * ε^3 := by
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (q.rate_change_closed h hy) e.rate)

theorem speed_estimate (hy : y ∈ Icc r t) :
    |eigenvalue i (pulled U X (y,a)) - (i.c + ε * (timingData i).V a)| ≤ (R*L+C)*ε^2 := by
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (q.speed_change h hy) e.speed)

omit h e in
private theorem affine {f : Scalar} {u v d : ℝ}
    (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hf : ∀ z ∈ Icc r t, DifferentiableAt ℝ f (z,a))
    (h₀ : |f (r,a) - (u + r*v)| ≤ C*d)
    (h₁ : ∀ z ∈ Ico r t, |fderiv ℝ f (z,a) (1,0) - v| ≤ D*(ε*d))
    (hy : y ∈ Icc r t) :
    |f (y,a) - (u + y*v)| ≤ (C + D*L)*d := by
  let F := fun z => f (z,a) - (u + z*v)
  have hh (z) (hz : z ∈ Icc r t) :
      HasDerivWithinAt F (fderiv ℝ f (z,a) (1,0) - v) (Icc r t) z := by
    have h₂ := (hf z hz).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_id' z).prodMk (hasDerivAt_const _ a))
    have h₃ := ((hasDerivAt_id' z).mul_const v).const_add u
    rw [one_mul] at h₃
    exact (h₂.sub h₃).hasDerivWithinAt
  have hv := norm_image_sub_le_of_norm_deriv_le_segment' hh
    (fun z hz => by rw [Real.norm_eq_abs]; exact h₁ z hz) y hy
  rw [Real.norm_eq_abs] at hv
  have hs := abs_sub_le (F y) (F r) 0
  rw [sub_zero,sub_zero] at hs
  refine hs.trans ((add_le_add hv h₀).trans ?_)
  calc
    _ = C*d + D*(ε*(y-r))*d := by ring
    _ ≤ C*d + D*L*d := by gcongr; exact q.duration hy
    _ = _ := by ring

theorem spacing_estimate (hC : 0 ≤ C) (hy : y ∈ Icc r t) :
    (timingData i).Spacing (C + (rateCost G H M L + C)*L) ε y a (spacing X (y,a)) := by
  have hM := h.raw
  have hG := h.coeff.nonneg
  have hG' := h.coeff.total_nonneg
  have hH := hM.trans h.upper
  have hL := (mul_nonneg q.pos.le (sub_nonneg.mpr hy.1)).trans (q.duration hy)
  have h₀ := e.J
  unfold Localization.Profile.Spacing at h₀ ⊢
  have he (s : ℝ) :
      1 + ε*s*(timingData i).P a + ε*(timingData i).B a + ε^2*s*(timingData i).Q a =
        (1 + ε*B i a) + s*(ε*(timingData i).P a + ε^2*Q i a) := by
    change 1 + ε*s*(timingData i).P a + ε*B i a + ε^2*s*Q i a = _
    ring
  rw [he] at h₀ ⊢
  apply q.affine (sq_nonneg _) (by unfold rateCost; positivity)
    (fun z hz => spacing_differentiable (q.ray z hz).smooth) h₀ _ hy
  intro z hz
  rw [show ε * ε^2 = ε^3 by ring]
  exact q.rate_estimate h e (Ico_subset_Icc_self hz)

theorem position_estimate (hC : 0 ≤ C) (hy : y ∈ Icc r t) :
    (timingData i).Position (C + (R*L+C)*L) ε y a (X (y,a)) := by
  have hL := (mul_nonneg q.pos.le (sub_nonneg.mpr hy.1)).trans (q.duration hy)
  have hR := h.nonneg
  have h₀ := e.position
  unfold Localization.Profile.Position at h₀ ⊢
  have he (s : ℝ) :
      a + (timingData i).c*s + ε*s*(timingData i).V a = a + s*(i.c + ε*(timingData i).V a) := by
    rw [timingData_c]
    ring
  rw [he] at h₀ ⊢
  apply q.affine q.pos.le (by positivity) (fun z hz => (q.ray z hz).diff) h₀ _ hy
  intro z hz
  have hz' := Ico_subset_Icc_self hz
  rw [(q.ray z hz').flow.self_of_nhds, ← sq]
  exact q.speed_estimate h e hz'

/-- A common constant for the six quantities, independent of ε,
the label and the distance to vanishing of the spacing. -/
def cost (C G H M R L : ℝ) :=
  max (StrongEstimate.total G * M * L + C)
    (max (H*L+C) (max (rateCost G H M L + C) (max (R*L+C)
      (max (C + (rateCost G H M L + C)*L) (C + (R*L+C)*L)))))

theorem propagate (hC : 0 ≤ C) (hy : y ∈ Icc r t) :
    Expansion i U X a y ε (cost C G H M R L) := by
  have hD : cost C G H M R L ≤ cost C G H M R L := le_rfl
  simp only [cost, max_le_iff] at hD
  have he := q.pos
  constructor
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (pulled U X (r,a)) _).trans ?_
    refine (add_le_add (q.state_change h hy) e.state).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hD.1 (sq_nonneg ε)
  · refine (abs_sub_le _ (amplitude i U X (r,a)) _).trans ?_
    refine (add_le_add (q.amplitude_change h hy) e.wave).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hD.2.1 (by positivity)
  · exact (q.rate_estimate h e hy).trans (mul_le_mul_of_nonneg_right hD.2.2.1 (by positivity))
  · exact (q.speed_estimate h e hy).trans (mul_le_mul_of_nonneg_right hD.2.2.2.1 (by positivity))
  · exact (q.spacing_estimate h e hC hy).trans
      (mul_le_mul_of_nonneg_right hD.2.2.2.2.1 (sq_nonneg _))
  · exact (q.position_estimate h e hC hy).trans
      (mul_le_mul_of_nonneg_right hD.2.2.2.2.2 he.le)

end Ray

/-- The open regular development can be represented by any extension
of the fields outside it. Equality in neighborhoods of the entry event
is sufficient to transfer all the entry conditions. -/
theorem Expansion.congr (e : Expansion i U X a r ε C) {U' : Field} {X' : Scalar}
    (hu : U =ᶠ[𝓝 (graph X (r,a))] U') (hx : X =ᶠ[𝓝 (r,a)] X') :
    Expansion i U' X' a r ε C := by
  have hg : graph X' (r,a) = graph X (r,a) := Prod.ext rfl hx.eq_of_nhds.symm
  have hv : pulled U' X' (r,a) = pulled U X (r,a) := by
    rw [pulled,pulled,Function.comp_apply,Function.comp_apply,hg,hu.eq_of_nhds]
  have hj : spacing X =ᶠ[𝓝 (r,a)] spacing X' := by
    filter_upwards [hx.eventuallyEq_nhds] with z hz
    exact DFunLike.congr_fun (hz.fderiv_eq (𝕜 := ℝ)) _
  have hw : amplitude i U' X' (r,a) = amplitude i U X (r,a) := by
    unfold amplitude PlaneEquations.wave component
    rw [hg,hj.eq_of_nhds,hu.eq_of_nhds,hu.fderiv_eq]
  constructor
  · rw [hv]; exact e.state
  · rw [hw]; exact e.wave
  · rw [← hj.fderiv_eq]; exact e.rate
  · rw [hv]; exact e.speed
  · rw [← hj.eq_of_nhds]; exact e.J
  · rw [← hx.eq_of_nhds]; exact e.position

section Uniform
open Family
variable {F : ℝ → Field} {Z : Family → ℝ → Scalar} {T : ℝ} {S : Set ℝ}

/-- The same C covers every regular segment issued from the initial
slab. No assumption on any second-order remainder occurs in this theorem. -/
theorem uniform (h : ∀ j, Scaled.Slab F (Z j) j T)
    (hc : IsCompact S) (hr : r ∈ Ico 0 T) (ha : ∀ a ∈ S, |a| + 9 ≤ r)
    (hk : IsCompact K) (ho : K ⊆ oblique) (hM : 0 ≤ M) (L : ℝ) :
    ∃ D > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ i U X a t, a ∈ S → Ray i U X a r t 1 ε K M L →
        (Scaled.physical ε ∘ F ε) =ᶠ[𝓝 (graph X (r,a))] U →
        Z i ε =ᶠ[𝓝 (r,a)] X →
        ∀ y ∈ Icc r t, Expansion i U X a y ε D := by
  obtain ⟨H,G,R,hb⟩ := bounds hk ho hM
  choose c hpos hentr using fun i => entry h i hc hr ha
  let C := ∑ i, c i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => (hpos i).le
  let D := Ray.cost C G H M R L
  refine ⟨|D| + 1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr hentr] with ε he
  intro i U X a t hS q hu hx y hy
  have hci : c i ≤ C := Finset.single_le_sum (fun i _ => (hpos i).le) (Finset.mem_univ i)
  have hg : graph (Z i ε) (r,a) = graph X (r,a) := Prod.ext rfl hx.eq_of_nhds
  rw [← hg] at hu
  have h₀ := ((he i a hS).congr hu hx).mono q.pos.le hci
  exact (q.propagate hb h₀ hC hy).mono q.pos.le
    ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))

/-- Insert the propagated expansions directly in the common graph
construction. All constants, including the graph width and lower bound
for the spacing, are independent of the four terminal times. -/
theorem before_graph (h : ∀ j, Scaled.Slab F (Z j) j T)
    (hc : IsCompact S) (hv : Convex ℝ S) (hm : ∀ i, firstLabel i ∈ S)
    (hr : r ∈ Ico 0 T) (ha : ∀ a ∈ S, |a| + 9 ≤ r)
    (hk : IsCompact K) (ho : K ⊆ oblique) (hM : 0 ≤ M)
    (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w γ D : ℝ, 0 < w ∧ 0 < γ ∧ 0 < D ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ roof : ℝ → ℝ,
        PlaneRoof.Graph (fun i => (timingData i).time ε - δ)
          (fun i => (timingData i).position ε)
          (rightFast.τ / 2 / ε) (2 * leftFast.τ / ε) (w/ε) roof ∧
        Cauchy.Admissible (fun x _ => roof x) ∧
        ∀ i U X a t, a ∈ S → Ray i U X a r t 1 ε K M L →
          (Scaled.physical ε ∘ F ε) =ᶠ[𝓝 (graph X (r,a))] U →
          Z i ε =ᶠ[𝓝 (r,a)] X →
          ∀ y ∈ Icc r t, y ≤ roof (X (y,a)) →
            Expansion i U X a y ε D ∧
            y ≤ (timingData i).time ε - δ ∧ γ*ε ≤ spacing X (y,a) := by
  obtain ⟨D,hD,hE⟩ := uniform h hc hr ha hk ho hM L
  obtain ⟨w,γ,hw,hγ,hg⟩ := four_plateaus hc hv hm hD.le hδ
  refine ⟨w,γ,D,hw,hγ,hD,?_⟩
  filter_upwards [hE,hg] with ε he hroof
  obtain ⟨roof,h₁,h₂,h₃⟩ := hroof
  refine ⟨roof,h₁,h₂,?_⟩
  intro i U X a t hS q hu hx y hy htop
  have e := he i U X a t hS q hu hx y hy
  exact ⟨e,h₃ i y a _ _ hS (hr.1.trans hy.1) htop e.J e.position⟩

end Uniform
end MHDFourCusp.MHD.Linearized.LongTime
end

