import MHDFourCusp.UnrestrictedSpacing
import MHDFourCusp.MixedTheorem

/-!
# Uniform estimates from the physical Cauchy problem

On a regular development with upper time bounded by L/ε, a small
fixed ball about the rest state is a consequence of the equations.
The constants below are chosen before ε, the upper graph and the
particular solution. The early and late estimates both include the
entry section whenever it lies in the development.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD
open PlaneFlow (Below Point)
open PlaneRays (α X Background Entrance)

variable {T : ℝ → ℝ} {U : PlaneRays.Profile} {K : Set State}
  {r L δ A τ ε C D : ℝ} {N p : ℕ} {z : Point}

structure Estimates (T : ℝ → ℝ) (U : PlaneRays.Profile) (K : Set State)
    (N p : ℕ) (τ A L ε C : ℝ) : Prop where
  regular : Regular T U ε
  bound : ∀ x, T x ≤ L/ε
  pos : 0 < ε
  small : ε ≤ 1
  bg : Background T U 1 K
  state : ∀ z, Below T z → ‖U z-rest‖ ≤ C*ε
  tail : ∀ z, Below T z → 1+2*z.1 ≤ |z.2| → U z = rest
  early : ∀ z, Below T z → z.1 ≤ τ → Entry.All U N z (C*ε)
  early_spacing : ∀ z, Below T z → z.1 ≤ τ → ∀ i,
    |Bootstrap.J (X U) (α U) i z - 1| ≤ C*ε
  early_chart : ∀ z, Below T z → z.1 ≤ τ → ∀ i,
    Mixed.Bounds i U (X U i) (Bootstrap.q (α U) i z) N 1 C ε
  late : ∀ z, Below T z → τ ≤ z.1 → Mixed.Uniform U N p A ε C z

namespace Estimates
variable (h : Estimates T U K N p τ A L ε C)
include h

theorem speed (i : Family) (hz : Below T z) : |eigenvalue i (U z)| < 2 :=
  h.bg.bound i z hz

theorem support (hz : Below T z) (hx : 1+2*L/ε ≤ |z.2|) : U z = rest := by
  have ht := hz.2.trans_le (h.bound z.2)
  rw [mul_div_assoc] at hx
  exact h.tail z hz (by linarith)

theorem support_germ (hz : Below T z) (ht : 0 < z.1) (hx : 1+2*L/ε ≤ |z.2|) :
    U =ᶠ[𝓝 z] fun _ => rest := by
  have h₁ := hz.2.trans_le (h.bound z.2)
  rw [mul_div_assoc] at hx
  have h₂ : ∀ᶠ y in 𝓝 z, 1+2*y.1 < |y.2| :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_fst)).eventually_lt
      continuousAt_snd.abs (by change 1 + 2*z.1 < |z.2|; linarith)
  filter_upwards [h.bg.open_below hz ht,h₂] with y hy hx'
  exact h.tail y hy hx'.le

end Estimates

theorem regular_tail (h : Regular T U ε) (hz : Below T z)
    (hx : 1+2*z.1 ≤ |z.2|) : U z = rest := by
  obtain ⟨F,hf⟩ := fixed_time (show 0 < z.1+1 by linarith [hz.1])
  exact h.tail hf hz (lt_add_one _) hx

theorem enlarge_uniform (h : Mixed.Uniform U N p A ε C z)
    (hε : 0 ≤ ε) (hle : C ≤ D) : Mixed.Uniform U N p A ε D z :=
  ⟨h.state.trans (mul_le_mul_of_nonneg_right hle hε),
   fun ext j k hk => (h.exterior ext j k hk).trans
     (mul_le_mul_of_nonneg_right hle (pow_nonneg hε _)),
   fun i hi => (h.strip i hi).mono hε hle, h.positive⟩

/-- Keeping the range condition separate permits a single choice of
small ball for all orders N and all exponents p. -/
theorem estimates_of_background (N : ℕ) (hp : 2 ≤ p) (hc : IsCompact K) (ho : K ⊆ oblique)
    (e : Entrance K τ A δ) (ha : Entry.radius δ p < A) (hl : 0 ≤ L) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Regular T U ε →
      (∀ x, T x ≤ L/ε) → Background T U 1 K → Estimates T U K N p τ A L ε C := by
  obtain ⟨M,hM⟩ := Entry.initial N
  obtain ⟨B,hB⟩ := Entry.costs N hc ho
  obtain ⟨G,hG⟩ := StrongEstimate.compact_coeff hc ho
  obtain ⟨I,_,hi⟩ := Mixed.short N hc ho e.time_pos
  obtain ⟨D,hd,hd'⟩ := Mixed.from_data N hp hc ho e ha hl
  let C := max D (max I (max (2*M) (max (4*B*M*τ) (StrongEstimate.total G*(2*M)*τ+M))))
  have hmax : max D (max I (max (2*M)
      (max (4*B*M*τ) (StrongEstimate.total G*(2*M)*τ+M)))) ≤ C := le_rfl
  simp only [max_le_iff] at hmax
  obtain ⟨d,i,m,b,g⟩ := hmax
  refine ⟨C,hd.trans_le d,?_⟩
  filter_upwards [hi,hd',Entry.small_window hM hB e.time_pos] with ε early late hw T U h ht bg
  have win := hw T U 1 bg h.datum
  have hlate (z) (hz : Below T z) (hτ : τ ≤ z.1) : Mixed.Uniform U N p A ε C z :=
    enlarge_uniform (late T U 1 bg h.datum z hz hτ
      ((sub_le_self _ e.time_pos.le).trans (hz.2.le.trans (ht _)))) win.pos.le d
  refine ⟨h,ht,win.pos,win.small,bg,?_,fun _ => regular_tail h,?_,?_,?_,hlate⟩
  · intro z hz
    rcases le_total z.1 τ with he | he
    · exact (win.state hG hz he).trans (mul_le_mul_of_nonneg_right g win.pos.le)
    exact (hlate z hz he).state
  · intro z hz he j k hk
    exact (win.all hz he j k hk).trans (mul_le_mul_of_nonneg_right m win.pos.le)
  · intro z hz he j
    exact (win.spacing hz he j).trans (mul_le_mul_of_nonneg_right b win.pos.le)
  · intro z hz he j
    exact (early T U 1 bg h.datum z hz he j).mono win.pos.le i

/-- An auxiliary cubic estimate suffices to put every small regular
solution in the same ball. Its width and entry time are independent
of the width and entry time for the desired exponent. -/
theorem estimates_on_ball (N : ℕ) (hp : 2 ≤ p) (hl : 0 ≤ L) (hd : 0 < δ)
    (ha : Entry.radius δ p < A) (ht : 2*A < δ*τ)
    (hr : 0 < r) (ho : Metric.closedBall rest r ⊆ oblique)
    (hb : ∀ i, ∀ u ∈ Metric.closedBall rest r, |eigenvalue i u| < 2)
    (hg : PlaneRays.Gap (Metric.closedBall rest r) (1/2)) (hd' : δ ≤ 1/2) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Regular T U ε →
      (∀ x, T x ≤ L/ε) → Estimates T U (Metric.closedBall rest r) N p τ A L ε C := by
  have e₀ : Entrance (Metric.closedBall rest r) 73 18 (1/2) :=
    ⟨hg,by norm_num,by norm_num,by norm_num⟩
  have ha₀ : Entry.radius (1/2) 3 < 18 := by norm_num [Entry.radius]
  have e : Entrance (Metric.closedBall rest r) τ A δ :=
    ⟨fun i j h u hu v hv => hd'.trans (hg i j h u hu v hv),
      lt_trans (zero_lt_one.trans_le (Entry.radius_one hd p)) ha,hd,ht⟩
  obtain ⟨F,hf⟩ := fixed_time (show 0 < (1:ℝ) by norm_num)
  obtain ⟨C,hC,he⟩ := estimates_of_background N hp (isCompact_closedBall rest r) ho e ha hl
  refine ⟨C,hC,?_⟩
  filter_upwards [he,control hf hr ho hb e₀ ha₀ hl] with ε hh hc T U h hT
  exact hh T U h hT (h.background hb (fun z hz =>
    Metric.ball_subset_closedBall (hc T U h z hz (hz.2.le.trans (hT z.2)))))

/-- The state ball may be chosen inside any prescribed neighborhood
of rest. No condition on the range of U occurs in the hypotheses. -/
theorem estimates_in {G : Set State} (hG : G ∈ 𝓝 rest) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ G ∧
      Metric.closedBall rest r ⊆ oblique ∧
      (∀ i, ∀ u ∈ Metric.closedBall rest r, |eigenvalue i u| < 2) ∧
      PlaneRays.Gap (Metric.closedBall rest r) (1/2) ∧
      ∀ (N p : ℕ) (L δ A τ : ℝ), 2 ≤ p → 0 ≤ L → 0 < δ → δ ≤ 1/2 →
        Entry.radius δ p < A → 2*A < δ*τ →
        ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Regular T U ε →
          (∀ x, T x ≤ L/ε) → Estimates T U (Metric.closedBall rest r) N p τ A L ε C := by
  obtain ⟨d,hd,ho,hb,hg⟩ := PlaneRays.rest_neighborhood
  obtain ⟨s,hs,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hG
  have sub' := Metric.closedBall_subset_closedBall (x := rest) (min_le_left d s)
  have hr := lt_min hd hs
  have ho' := sub'.trans ho
  have hb' : ∀ i, ∀ u ∈ Metric.closedBall rest (min d s), |eigenvalue i u| < 2 :=
    fun i u hu => hb i u (sub' hu)
  have hg' : PlaneRays.Gap (Metric.closedBall rest (min d s)) (1/2) :=
    fun i j hij u hu v hv => hg i j hij u (sub' hu) v (sub' hv)
  refine ⟨min d s,hr,(Metric.closedBall_subset_closedBall (min_le_right d s)).trans sub,
    ho',hb',hg',?_⟩
  intro N p L δ A τ hp hl hd hd' ha ht
  exact estimates_on_ball N hp hl hd ha ht hr ho' hb' hg' hd'

theorem Estimates.background_of_subset {G : Set State}
    (h : Estimates T U K N p τ A L ε C) (hs : K ⊆ G) : Background T U 1 G :=
  ⟨h.bg.slope,h.bg.physical,h.bg.smooth,fun z hz => hs (h.bg.states z hz),h.bg.bound⟩

/-- Uniform early and late estimates with no prescribed state range. -/
theorem estimates (N : ℕ) (hp : 2 ≤ p) (hl : 0 ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (ha : Entry.radius δ p < A) (ht : 2*A < δ*τ) :
    ∃ K : Set State, IsCompact K ∧ K ⊆ oblique ∧ Entrance K τ A δ ∧
      ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U, Regular T U ε →
        (∀ x, T x ≤ L/ε) → Estimates T U K N p τ A L ε C := by
  obtain ⟨r,hr,ho,hb,hg⟩ := PlaneRays.rest_neighborhood
  have e : Entrance (Metric.closedBall rest r) τ A δ :=
    ⟨fun i j h u hu v hv => hd'.trans (hg i j h u hu v hv),
      lt_trans (zero_lt_one.trans_le (Entry.radius_one hd p)) ha,hd,ht⟩
  exact ⟨_,isCompact_closedBall rest r,ho,e,
    estimates_on_ball N hp hl hd ha ht hr ho hb hg hd'⟩

end MHDFourCusp.Regional
end
