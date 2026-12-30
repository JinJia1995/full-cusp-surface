import MHDFourCusp.GeneralTube
import MHDFourCusp.GeneralConvex

/-!
# Plane estimates on unrestricted smooth developments

Fix a positive horizon before selecting the amplitude. Capping a
possibly longer graph only serves to establish compact state control.
The estimates concern the same physical solution and its original rays.
-/

set_option autoImplicit false
set_option maxHeartbeats 590000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneEquations (SolutionAt)
open PlaneFlow (Below Slope)
open PlaneRays (Background Entrance X α)
open Bootstrap (amp J q Exterior)
open Wall (spatial mhd)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {D r L A τ : ℝ} {K : Set State} {n : ℕ}

def cap (T : ℝ → ℝ) (L ε : ℝ) (x : ℝ) := min (T x) ((L+1)/ε)

theorem capped_background (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (hk : IsCompact K) (hz : K ⊆ zone) (hr : 0 < r)
    (hK : ∀ u ∈ fields, Metric.closedBall (background u) r ⊆ K) (hl : 0 ≤ L) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U, Slope T → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      (∀ z, Below T z → SolutionAt (b p) U z) →
      (∀ z, Below T z → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U y) →
      Background (cap T L ε) U (b p) K ∧ (∀ x, 0 < cap T L ε x) ∧
      (∀ z, Below T z → z.1 ≤ L/ε → Below (cap T L ε) z) := by
  filter_upwards [tube_control hb hc h hf hd hs hk hz hr hK (L := L+1) (by positivity),
    self_mem_nhdsWithin] with ε ht hε
  intro p T U ht' hp h₀ hu hu'
  have he : (0:ℝ) < ε := hε
  have hv := ht p T U ht' hp h₀ hu hu'
  have sub (z) (hw : Below (cap T L ε) z) : Below T z :=
    ⟨hw.1,(lt_min_iff.mp hw.2).1⟩
  have states (z) (hw : Below (cap T L ε) z) : U z ∈ K :=
    hK _ (hb p) (Metric.ball_subset_closedBall (hv z (sub z hw) (lt_min_iff.mp hw.2).2.le))
  refine ⟨⟨?_,fun z hw => hu z (sub _ hw),fun z hw => hu' z (sub _ hw),states,
    fun i z hw => zone_speed i (hz (states z hw))⟩,
    fun x => lt_min (hp x) (by positivity),?_⟩
  · intro x y
    unfold cap
    rw [sub_le_iff_le_add,add_min]
    exact le_min (le_trans (min_le_left _ _) (sub_le_iff_le_add.mp (ht' x y)))
      ((min_le_right _ _).trans (le_add_of_nonneg_left (by positivity)))
  · intro z hw htime
    exact ⟨hw.1,lt_min hw.2 (htime.trans_lt (div_lt_div_of_pos_right (lt_add_one _) he))⟩

theorem regular_estimates (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0) (N : ℕ)
    (hn : 2 ≤ n) (ha : D * (17:ℝ)^(n-2) < A) (ht : 4*A < τ) (hl : 0 ≤ L) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U, Slope T → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      (∀ z, Below T z → SolutionAt (b p) U z) →
      (∀ z, Below T z → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ U y) →
      ∀ z, Below T z → z.1 ≤ L/ε →
      ‖U z - background (b p)‖ ≤ C*ε ∧ (∀ i, 0 < J (X U) (α U) i z) ∧
      (z.1 ≤ τ → ∀ i, Mixed.Bounds i U (X U i) (q (α U) i z) N 1 C ε ∧
        ∀ m ≤ N, |spatial mhd i m U z -
          ε * iteratedDeriv m (deriv (projection (b p) (φ p) i)) (α U i z)| ≤ C*ε^2) ∧
      (τ ≤ z.1 →
        (Exterior (α U) A z → ∀ j m, m ≤ N → |spatial mhd j m U z| ≤ C*ε^n) ∧
        ∀ i, |α U i z| ≤ A →
          |amp U (X U) (α U) i z - ε*deriv (projection (b p) (φ p) i) (α U i z)| ≤ C*ε^2 ∧
          Mixed.Bounds i U (X U i) (q (α U) i z) N n C ε) := by
  obtain ⟨r,hr,hk,_,hz,hK⟩ := convex_tube
  let K := Metric.cthickening r (background '' fields)
  have ho : K ⊆ oblique := fun _ hu => (hz hu).1
  have ha' : D * Entry.radius (1/2) n < A := by norm_num [Entry.radius]; exact ha
  have hA : 0 < A := lt_of_le_of_lt (by positivity) ha
  have e : Entrance K τ A (1/2) := ⟨zone_gap hz,hA,by norm_num,by linarith⟩
  obtain ⟨G,hG⟩ := StrongEstimate.compact_coeff hk ho
  obtain ⟨M,F,_,_,hw⟩ := windows hb hc h hf hs N hk ho e.time_pos
  obtain ⟨D₀,_,hshort⟩ := short_mixed hb hc h hf hs N hk ho e.time_pos
  obtain ⟨D₁,hD₁,hlong⟩ := regional_mixed hb hc h hf hd hs N hn hk hz e ha' hl
  let C := max D₁ (max D₀ (max (StrongEstimate.total G*(2*M)*τ + M) (F*(2*M)^2*τ + M)))
  have bounds : D₁ ≤ C ∧ D₀ ≤ C ∧ StrongEstimate.total G*(2*M)*τ + M ≤ C ∧
      F*(2*M)^2*τ + M ≤ C := by
    rw [← max_le_iff,← max_le_iff,← max_le_iff]
  obtain ⟨b₁,b₂,b₃,b₄⟩ := bounds
  refine ⟨C,hD₁.trans_le b₁,?_⟩
  filter_upwards [capped_background hb hc h hf hd hs hk hz hr hK hl,hw,hshort,hlong]
    with ε cap' win short long
  intro p T U hg hp h₀ hu hu' z hz' htime
  obtain ⟨bg,hp',sub⟩ := cap' p T U hg hp h₀ hu hu'
  have hbelow := sub z hz' htime
  have w := win p _ U bg hp' h₀
  have he := w.pos.le
  have late (hτ : τ ≤ z.1) :=
    long p _ U bg hp' h₀ z hbelow hτ ((sub_le_self _ e.time_pos.le).trans htime)
  refine ⟨?_,?_,?_,?_⟩
  · rcases le_total z.1 τ with hτ|hτ
    · exact (w.state hG hbelow hτ).trans (mul_le_mul_of_nonneg_right b₃ he)
    · exact (late hτ).1.trans (mul_le_mul_of_nonneg_right b₁ he)
  · intro i
    change 0 < Interaction.spacing (X U i) (z.1,α U i z)
    rw [bg.jacobian i hbelow]
    exact Real.exp_pos _
  · intro hτ i
    exact ⟨(short p _ U bg hp' h₀ z hbelow hτ i).mono he b₂,fun m hm =>
      (w.wave hbelow hτ i m hm).trans (mul_le_mul_of_nonneg_right b₄ (sq_nonneg _))⟩
  · intro hτ
    obtain ⟨_,hout,_,hin⟩ := late hτ
    refine ⟨fun ext j m hm =>
      (hout ext j m hm).trans (mul_le_mul_of_nonneg_right b₁ (pow_nonneg he _)),?_⟩
    intro i hi
    exact ⟨(hin i hi).1.trans (mul_le_mul_of_nonneg_right b₁ (sq_nonneg _)),
      (hin i hi).2.mono he b₁⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.regular_estimates
