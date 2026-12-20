import FullCuspModel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import BranchInverse
import FiberMinimum
import LevelInverse

/-!
# Inverse leaves of a strictly compressing spacing

For each transverse point y, restrict the spacing to the time interval
[t₀, top y] and the label interval [-r,r]. The upper time is allowed to
depend on y. No minimizer or inverse time is included in the data.
The time derivative is only used in the open interval.

The construction first selects the zero A of the label derivative. The
curvature bounds make A the unique minimizer. Comparing the two minima
using each other's labels gives two-sided time increments, without
differentiating A or assuming transverse regularity. The inverse time θ
is then selected for every level in the closed range, including zero
whenever it is attained.
-/

namespace Cusp.FullLeaves
open Set Filter
open scoped Topology ContDiff
noncomputable section

/-- The label endpoints bracket the critical point. All derivative
assumptions are on the ambient spacing, before any change of time. -/
structure Strip (Y : Type*) where
  t₀ : ℝ
  top : Y → ℝ
  r : ℝ
  κ : ℝ
  K : ℝ
  c : ℝ
  C : ℝ
  J : ℝ → Y → ℝ → ℝ
  Ja : ℝ → Y → ℝ → ℝ
  Jaa : ℝ → Y → ℝ → ℝ
  Jt : ℝ → Y → ℝ → ℝ
  ordered : ∀ y, t₀ < top y
  radius : 0 < r
  curvature : 0 < κ
  rate : 0 < c
  edges : ∀ y, ∀ t ∈ Icc t₀ (top y), Ja t y (-r) < 0 ∧ 0 < Ja t y r
  label : ∀ y, ∀ t ∈ Icc t₀ (top y), ∀ a ∈ Icc (-r) r,
    HasDerivAt (J t y) (Ja t y a) a ∧ HasDerivAt (Ja t y) (Jaa t y a) a ∧
    κ ≤ Jaa t y a ∧ Jaa t y a ≤ K
  continuous : ∀ y, ∀ a ∈ Icc (-r) r, ContinuousOn (fun t => J t y a) (Icc t₀ (top y))
  time : ∀ y, ∀ t ∈ Ioo t₀ (top y), ∀ a ∈ Icc (-r) r,
    HasDerivAt (fun s => J s y a) (Jt t y a) t ∧ c ≤ -Jt t y a ∧ -Jt t y a ≤ C

namespace Strip
variable {Y : Type*} (S : Strip Y) {y : Y} {s t a δ η : ℝ}

def times (y : Y) := Icc S.t₀ (S.top y)
def labels := Icc (-S.r) S.r

theorem start_mem (y : Y) : S.t₀ ∈ S.times y := left_mem_Icc.mpr (S.ordered y).le
theorem top_mem (y : Y) : S.top y ∈ S.times y := right_mem_Icc.mpr (S.ordered y).le
theorem zero_mem : (0 : ℝ) ∈ S.labels := ⟨neg_nonpos.mpr S.radius.le, S.radius.le⟩

theorem critical (ht : t ∈ S.times y) :
    ∃ a, FromGraph.InnerRoot (S.Ja t y) (-S.r) S.r 0 a :=
  FromGraph.branch_root (neg_le_self S.radius.le)
    (fun p hp => (S.label y t ht p hp).2.1)
    (fun p hp => S.curvature.trans_le (S.label y t ht p hp).2.2.1)
    (S.edges y t ht).1 (S.edges y t ht).2

/-- Values of the selected functions outside their stated domains
play no role. -/
def A (t : ℝ) (y : Y) : ℝ := by
  classical
  exact if h : t ∈ S.times y then Classical.choose (S.critical h) else 0

def m (t : ℝ) (y : Y) : ℝ := S.J t y (S.A t y)

theorem A_root (ht : t ∈ S.times y) :
    FromGraph.InnerRoot (S.Ja t y) (-S.r) S.r 0 (S.A t y) := by
  rw [A, dif_pos ht]
  exact Classical.choose_spec (S.critical ht)

theorem A_mem (ht : t ∈ S.times y) : S.A t y ∈ S.labels :=
  Ioo_subset_Icc_self (S.A_root ht).1

theorem stationary (ht : t ∈ S.times y) : S.Ja t y (S.A t y) = 0 := (S.A_root ht).2.1

theorem quadratic (ht : t ∈ S.times y) (ha : a ∈ S.labels) :
    S.m t y + S.κ/2*(a-S.A t y)^2 ≤ S.J t y a ∧
    S.J t y a ≤ S.m t y + S.K/2*(a-S.A t y)^2 := by
  simpa only [m, S.stationary ht, zero_mul, add_zero] using
    SimpleWave.fiber_taylor (S.A_mem ht) ha (S.label y t ht)

theorem minimum (ht : t ∈ S.times y) (ha : a ∈ S.labels) : S.m t y ≤ S.J t y a :=
  (le_add_of_nonneg_right (mul_nonneg (half_pos S.curvature).le (sq_nonneg _))).trans
    (S.quadratic ht ha).1

theorem minimum_iff (ht : t ∈ S.times y) (ha : a ∈ S.labels) :
    S.J t y a = S.m t y ↔ a = S.A t y := by
  constructor
  · intro eq
    by_contra h
    have pos := mul_pos (half_pos S.curvature) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    exact (lt_of_lt_of_le (lt_add_of_pos_right _ pos) (S.quadratic ht ha).1).ne eq.symm
  · rintro rfl
    rfl

theorem increment (hs : s ∈ S.times y) (ht : t ∈ S.times y) (hst : s ≤ t)
    (ha : a ∈ S.labels) :
    S.c*(t-s) ≤ S.J s y a - S.J t y a ∧ S.J s y a - S.J t y a ≤ S.C*(t-s) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have sub : Icc s t ⊆ S.times y := Icc_subset_Icc hs.1 ht.2
  have int : Ioo s t ⊆ Ioo S.t₀ (S.top y) := Ioo_subset_Ioo hs.1 ht.2
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (fun v => S.J v y a)
    (fun v => S.Jt v y a) hlt ((S.continuous y a ha).mono sub)
    (fun v hv => (S.time y v (int hv) a ha).1)
  have pos := sub_pos.mpr hlt
  have eq := (eq_div_iff pos.ne').mp he
  have bounds := (S.time y z (int hz) a ha).2
  constructor
  · linarith only [eq, mul_le_mul_of_nonneg_right bounds.1 pos.le]
  · linarith only [eq, mul_le_mul_of_nonneg_right bounds.2 pos.le]

/-- To bound the drop from below use the old minimizer at the new
time. Use the new minimizer at the old time for the reverse bound. -/
theorem m_increment (hs : s ∈ S.times y) (ht : t ∈ S.times y) (hst : s ≤ t) :
    S.c*(t-s) ≤ S.m s y - S.m t y ∧ S.m s y - S.m t y ≤ S.C*(t-s) :=
  ⟨(S.increment hs ht hst (S.A_mem hs)).1.trans
      (sub_le_sub_left (S.minimum ht (S.A_mem hs)) _),
    (sub_le_sub_right (S.minimum hs (S.A_mem ht)) _).trans
      (S.increment hs ht hst (S.A_mem ht)).2⟩

theorem m_antitone (y : Y) : StrictAntiOn (fun v => S.m v y) (S.times y) := by
  intro u hu v hv huv
  exact sub_pos.mp ((mul_pos S.rate (sub_pos.mpr huv)).trans_le
    (S.m_increment hu hv huv.le).1)

theorem m_distance (hs : s ∈ S.times y) (ht : t ∈ S.times y) :
    S.c*|t-s| ≤ |S.m s y-S.m t y| ∧ |S.m s y-S.m t y| ≤ S.C*|t-s| := by
  have aux {u v : ℝ} (hu : u ∈ S.times y) (hv : v ∈ S.times y) (h : u ≤ v) :
      S.c*|v-u| ≤ |S.m u y-S.m v y| ∧ |S.m u y-S.m v y| ≤ S.C*|v-u| := by
    have h' : S.m v y ≤ S.m u y := (S.m_antitone y).antitoneOn hu hv h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h')]
    exact S.m_increment hu hv h
  rcases le_total s t with h | h
  · exact aux hs ht h
  · rw [abs_sub_comm t s,abs_sub_comm (S.m s y)]
    exact aux ht hs h

theorem m_continuous (y : Y) : ContinuousOn (fun t => S.m t y) (S.times y) := by
  apply LipschitzOnWith.continuousOn (K := S.C.toNNReal)
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro u hu v hv
  change dist (S.m u y) (S.m v y) ≤ _
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm u v]
  exact (S.m_distance hu hv).2.trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))

/-- The full range may vary with y. -/
def levels (y : Y) := Icc (S.m (S.top y) y) (S.m S.t₀ y)

theorem m_mem (ht : t ∈ S.times y) : S.m t y ∈ S.levels y :=
  ⟨(S.m_antitone y).antitoneOn ht (S.top_mem y) ht.2,
    (S.m_antitone y).antitoneOn (S.start_mem y) ht ht.1⟩

theorem root (hδ : δ ∈ S.levels y) : ∃! t, t ∈ S.times y ∧ S.m t y = δ := by
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc' (S.ordered y).le (S.m_continuous y) hδ
  exact ⟨v,⟨hv,eq⟩,fun u hu => (S.m_antitone y).injOn hu.1 hv (hu.2.trans eq.symm)⟩

def θ (δ : ℝ) (y : Y) : ℝ := by
  classical
  exact if h : δ ∈ S.levels y then Classical.choose (S.root h).exists else S.t₀

theorem θ_spec (hδ : δ ∈ S.levels y) :
    S.θ δ y ∈ S.times y ∧ S.m (S.θ δ y) y = δ := by
  rw [θ, dif_pos hδ]
  exact Classical.choose_spec (S.root hδ).exists

theorem θ_unique (ht : t ∈ S.times y) (h : S.m t y = δ) :
    t = S.θ δ y := by
  have hδ : δ ∈ S.levels y := h ▸ S.m_mem ht
  exact (S.root hδ).unique ⟨ht,h⟩ (S.θ_spec hδ)

theorem θ_m (ht : t ∈ S.times y) : S.θ (S.m t y) y = t :=
  (S.θ_unique ht rfl).symm

theorem θ_antitone (y : Y) : StrictAntiOn (fun d => S.θ d y) (S.levels y) := by
  intro d hd e he hde
  by_contra! h
  have h' : S.m (S.θ e y) y ≤ S.m (S.θ d y) y :=
    (S.m_antitone y).antitoneOn (S.θ_spec hd).1 (S.θ_spec he).1 h
  rw [(S.θ_spec he).2, (S.θ_spec hd).2] at h'
  exact not_le.mpr hde h'

theorem θ_distance (hδ : δ ∈ S.levels y) (hη : η ∈ S.levels y) :
    S.c*|S.θ δ y-S.θ η y| ≤ |δ-η| ∧ |δ-η| ≤ S.C*|S.θ δ y-S.θ η y| := by
  have h := S.m_distance (S.θ_spec hδ).1 (S.θ_spec hη).1
  rwa [(S.θ_spec hη).2,(S.θ_spec hδ).2,abs_sub_comm (S.θ η y)] at h

theorem θ_continuous (y : Y) : ContinuousOn (fun d => S.θ d y) (S.levels y) := by
  apply LipschitzOnWith.continuousOn (K := (S.c⁻¹).toNNReal)
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro d hd e he
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (inv_nonneg.mpr S.rate.le),
    le_inv_mul_iff₀ S.rate]
  exact (S.θ_distance hd he).1

/-- The leaf is characterized either by the two scalar equations or
by the minimum. The equations determine the time and label together. -/
theorem joint_iff (hδ : δ ∈ S.levels y) (ht : t ∈ S.times y) (ha : a ∈ S.labels) :
    (S.J t y a = δ ∧ S.Ja t y a = 0) ↔ (t = S.θ δ y ∧ a = S.A (S.θ δ y) y) := by
  constructor
  · rintro ⟨hJ,hJa⟩
    have eq := (S.A_root ht).2.2 a ha hJa
    rw [eq] at hJ
    have he := S.θ_unique ht hJ
    exact ⟨he,he ▸ eq⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨(S.θ_spec hδ).2, S.stationary ht⟩

theorem leaf_spacing (hδ : δ ∈ S.levels y) (ha : a ∈ S.labels) :
    δ + S.κ/2*(a-S.A (S.θ δ y) y)^2 ≤ S.J (S.θ δ y) y a ∧
    S.J (S.θ δ y) y a ≤ δ + S.K/2*(a-S.A (S.θ δ y) y)^2 := by
  have h := S.quadratic (S.θ_spec hδ).1 ha
  rwa [(S.θ_spec hδ).2] at h

theorem leaf_positive (hδ : δ ∈ S.levels y) (hd : 0 < δ)
    (ht : t ∈ S.times y) (hle : t ≤ S.θ δ y) (ha : a ∈ S.labels) :
    0 < S.J t y a := by
  have h : S.m (S.θ δ y) y ≤ S.m t y :=
    (S.m_antitone y).antitoneOn ht (S.θ_spec hδ).1 hle
  rw [(S.θ_spec hδ).2] at h
  exact hd.trans_le (h.trans (S.minimum ht ha))

/-- A crossing test requiring only one nonpositive value on the last
fiber. No minimum at the terminal time needs to be prescribed. -/
theorem levels_cover {d : ℝ} (h₀ : ∀ p ∈ S.labels, d ≤ S.J S.t₀ y p)
    (h₁ : ∃ p ∈ S.labels, S.J (S.top y) y p ≤ 0) :
    Icc 0 d ⊆ S.levels y := by
  obtain ⟨p,hp,he⟩ := h₁
  exact Icc_subset_Icc ((S.minimum (S.top_mem y) hp).trans he)
    (h₀ _ (S.A_mem (S.start_mem y)))

/-- Alternative crossing test for a domain with a continuation
criterion. If a positive spacing floor would force the solution to
reach the outer horizon, and the value there cannot be positive, the
actual upper fiber has minimum zero. -/
theorem terminal_of_continuation {horizon : ℝ}
    (before : ∀ v ∈ Ico S.t₀ (S.top y), ∀ p ∈ S.labels, 0 < S.J v y p)
    (extend : (∃ j : ℝ, 0 < j ∧ ∀ v ∈ Ico S.t₀ (S.top y),
      ∀ p ∈ S.labels, j ≤ S.J v y p) → horizon ≤ S.top y)
    (outer : horizon ≤ S.top y → ∃ p ∈ S.labels, S.J (S.top y) y p ≤ 0) :
    S.m (S.top y) y = 0 := by
  have pos : 0 < S.m S.t₀ y :=
    before S.t₀ ⟨le_rfl,S.ordered y⟩ _ (S.A_mem (S.start_mem y))
  apply le_antisymm
  · by_contra! hp
    have endtime := extend ⟨S.m (S.top y) y,hp,fun v hv p hp' =>
      (S.m_mem (Ico_subset_Icc_self hv)).1.trans (S.minimum (Ico_subset_Icc_self hv) hp')⟩
    obtain ⟨p,hp',hz⟩ := outer endtime
    exact not_le.mpr hp ((S.minimum (S.top_mem y) hp').trans hz)
  · by_contra! hn
    have hz : (0:ℝ) ∈ S.levels y := ⟨hn.le,pos.le⟩
    obtain ⟨hu,he⟩ := S.θ_spec hz
    have hlt : S.θ 0 y < S.top y := lt_of_le_of_ne hu.2 (fun eq => by
      rw [eq] at he
      exact hn.ne he)
    exact (show 0 < S.m (S.θ 0 y) y from
      before _ ⟨hu.1,hlt⟩ _ (S.A_mem hu)).ne he.symm

def T (y : Y) := S.θ 0 y
def b (y : Y) := S.A (S.T y) y

theorem T_spec (hz : (0:ℝ) ∈ S.levels y) :
    S.T y ∈ S.times y ∧ S.m (S.T y) y = 0 := S.θ_spec hz

theorem before_iff (hz : (0:ℝ) ∈ S.levels y) (ht : t ∈ S.times y) :
    t < S.T y ↔ ∀ p ∈ S.labels, 0 < S.J t y p := by
  obtain ⟨hT,he⟩ := S.T_spec hz
  constructor
  · intro h p hp
    exact he ▸ (S.m_antitone y ht hT h).trans_le (S.minimum ht hp)
  · intro h
    by_contra! hle
    have hu : S.m t y ≤ S.m (S.T y) y := (S.m_antitone y).antitoneOn hT ht hle
    exact not_le.mpr (h _ (S.A_mem ht)) (hu.trans_eq he)

/-- A time estimate at a general transverse position, with no
assumption that this position is among the earliest contacts. -/
theorem time_distance (hz : (0:ℝ) ∈ S.levels y) (ht : t ∈ S.times y) :
    S.c*|t-S.T y| ≤ |S.m t y| ∧ |S.m t y| ≤ S.C*|t-S.T y| := by
  have h := S.m_distance ht (S.T_spec hz).1
  rwa [(S.T_spec hz).2,sub_zero,abs_sub_comm (S.T y)] at h

theorem terminal_iff (hz : (0:ℝ) ∈ S.levels y) (ha : a ∈ S.labels) :
    S.J (S.T y) y a = 0 ↔ a = S.b y := by
  have h := S.minimum_iff (S.T_spec hz).1 ha
  rwa [(S.T_spec hz).2] at h

/-- Keep the terminal label fixed when comparing times. This avoids
any drift estimate for the moving critical point. -/
theorem spacing (hz : (0:ℝ) ∈ S.levels y) (ht : t ∈ S.times y)
    (hle : t ≤ S.T y) (ha : a ∈ S.labels) :
    S.c*(S.T y-t) + S.κ/2*(a-S.b y)^2 ≤ S.J t y a ∧
    S.J t y a ≤ S.C*(S.T y-t) + S.K/2*(a-S.b y)^2 := by
  obtain ⟨hT,he⟩ := S.T_spec hz
  have htaylor := S.quadratic hT ha
  rw [he,zero_add,zero_add] at htaylor
  have h := S.increment ht hT hle ha
  unfold b
  exact ⟨by linarith only [htaylor.1,h.1],by linarith only [htaylor.2,h.2]⟩

/-- The curvature estimate controls distance to the moving minimizer.
The bound also holds on the zero leaf. -/
theorem distance_to_minimum (ht : t ∈ S.times y) (hm : 0 ≤ S.m t y)
    (ha : a ∈ S.labels) :
    |a-S.A t y| ≤ Real.sqrt (2/S.κ) * Real.sqrt (S.J t y a) := by
  have hp := S.curvature
  have h : (a-S.A t y)^2 ≤ 2/S.κ*S.J t y a := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [(S.quadratic ht ha).1,hm]
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_mul (by positivity : 0 ≤ 2/S.κ)]
    using Real.sqrt_le_sqrt h

/-- Use the same slope at every label on the fiber. A bound on the
label derivative of the resulting tangential quantity gives the square
root gain, even if the transverse derivative alone does not vanish. -/
theorem sqrt_gain (ht : t ∈ S.times y) (hm : 0 ≤ S.m t y) (ha : a ∈ S.labels)
    {F D : ℝ → ℝ} {B : ℝ}
    (vanish : F (S.A t y) = 0)
    (bound : ∀ p ∈ S.labels, HasDerivAt F (D p) p ∧ |D p| ≤ B) :
    |F a| ≤ B * Real.sqrt (2/S.κ) * Real.sqrt (S.J t y a) := by
  have hb : 0 ≤ B := (abs_nonneg _).trans (bound _ ha).2
  have h (u v : ℝ) (hu : u ∈ S.labels) (hv : v ∈ S.labels) (huv : u < v) :
      |F v-F u| ≤ B*|v-u| := by
    obtain ⟨z,hz,eq⟩ := FromGraph.branch_secant (fun p hp => (bound p hp).1) hu hv huv
    rw [eq,abs_mul]
    exact mul_le_mul_of_nonneg_right (bound z hz).2 (abs_nonneg _)
  have lip : |F a-F (S.A t y)| ≤ B*|a-S.A t y| := by
    rcases lt_trichotomy (S.A t y) a with hlt|he|hlt
    · exact h _ _ (S.A_mem ht) ha hlt
    · simp [he]
    · rw [abs_sub_comm,abs_sub_comm a]
      exact h _ _ ha (S.A_mem ht) hlt
  rw [vanish,sub_zero] at lip
  rw [mul_assoc]
  exact lip.trans (mul_le_mul_of_nonneg_left (S.distance_to_minimum ht hm ha) hb)

theorem Ja_sqrt (ht : t ∈ S.times y) (hm : 0 ≤ S.m t y) (ha : a ∈ S.labels) :
    |S.Ja t y a| ≤ S.K * Real.sqrt (2/S.κ) * Real.sqrt (S.J t y a) := by
  apply S.sqrt_gain ht hm ha (D := S.Jaa t y) (S.stationary ht)
  intro p hp
  obtain ⟨_,h,lo,hi⟩ := S.label y t ht p hp
  exact ⟨h,(abs_of_nonneg (S.curvature.le.trans lo)).trans_le hi⟩

/-- Here D is a transverse derivative of J on a fixed fiber. -/
def tilt (t : ℝ) (y : Y) (D : ℝ → ℝ) := -D (S.A t y) / S.Jt t y (S.A t y)

theorem tilt_cancel (ht : t ∈ Ioo S.t₀ (S.top y)) (D : ℝ → ℝ) :
    D (S.A t y) + S.tilt t y D * S.Jt t y (S.A t y) = 0 := by
  have h := S.rate.trans_le (S.time y t ht _ (S.A_mem (Ioo_subset_Icc_self ht))).2.1
  rw [tilt,div_mul_cancel₀ _ (neg_pos.mp h).ne,add_neg_cancel]

theorem tilt_bound (ht : t ∈ Ioo S.t₀ (S.top y)) (D : ℝ → ℝ) :
    |S.tilt t y D| ≤ |D (S.A t y)| / S.c := by
  have h := (S.time y t ht _ (S.A_mem (Ioo_subset_Icc_self ht))).2.1
  rw [tilt,abs_div,abs_neg]
  exact div_le_div_of_nonneg_left (abs_nonneg _) S.rate (h.trans (neg_le_abs _))

theorem tilted_sqrt (ht : t ∈ Ioo S.t₀ (S.top y)) (hm : 0 ≤ S.m t y)
    (ha : a ∈ S.labels) {B L : ℝ} {D Da Ta : ℝ → ℝ}
    (hd : ∀ p ∈ S.labels, HasDerivAt D (Da p) p ∧ |Da p| ≤ B)
    (hd' : ∀ p ∈ S.labels, HasDerivAt (S.Jt t y) (Ta p) p ∧ |Ta p| ≤ L) :
    |D a + S.tilt t y D * S.Jt t y a| ≤
      (B + |S.tilt t y D| * L) * Real.sqrt (2/S.κ) * Real.sqrt (S.J t y a) := by
  apply S.sqrt_gain (Ioo_subset_Icc_self ht) hm ha
    (F := fun p => D p + S.tilt t y D * S.Jt t y p)
    (D := fun p => Da p + S.tilt t y D * Ta p) (S.tilt_cancel ht D)
  intro p hp
  refine ⟨(hd p hp).1.add ((hd' p hp).1.const_mul _),?_⟩
  exact (abs_add_le _ _).trans (add_le_add (hd p hp).2
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hd' p hp).2 (abs_nonneg _))))

/-- A quantitative perturbation statement on any common part of
two fibers. Only the values of J at the two minima enter. -/
theorem compare {S' : Strip Y} {t' ε : ℝ}
    (ht : t ∈ S.times y) (ht' : t' ∈ S'.times y)
    (ha : S.A t y ∈ S'.labels) (ha' : S'.A t' y ∈ S.labels)
    (lo : S'.J t' y (S.A t y) ≤ S.J t y (S.A t y) + ε)
    (hi : S.J t y (S'.A t' y) ≤ S'.J t' y (S'.A t' y) + ε) :
    |S.m t y - S'.m t' y| ≤ ε := by
  have h₁ : S'.m t' y ≤ S.m t y + ε := (S'.minimum ht' ha).trans lo
  have h₂ : S.m t y ≤ S'.m t' y + ε := (S.minimum ht ha').trans hi
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end Strip

section Implicit
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  {k : WithTop ℕ∞}

/-- A scalar implicit germ of finite regularity. The last statement
identifies *any* nearby zero, including a zero selected on a closed
boundary before the local inverse was constructed. -/
theorem implicit_zero {F : D × ℝ → ℝ} {x : D} {a c : ℝ} (hk : 1 ≤ k)
    (smooth : ContDiffAt ℝ k F (x,a))
    (hd : HasDerivAt (fun r => F (x,r)) c a) (hc : c ≠ 0) (hz : F (x,a) = 0) :
    ∃ f : D → ℝ, ContDiffAt ℝ k f x ∧ f x = a ∧
      ∀ᶠ z in 𝓝 (x,a), F z = 0 → f z.1 = z.2 := by
  let B := fderiv ℝ F (x,a)
  have hB : HasFDerivAt F B (x,a) := (smooth.differentiableAt hk).hasFDerivAt
  have line : HasDerivAt (fun r : ℝ => (x,r)) (0,1) a :=
    (hasDerivAt_const a x).prodMk (hasDerivAt_id' a)
  have hbc : B (0,1) = c := (hB.comp_hasDerivAt a line).unique hd
  obtain ⟨L,hL⟩ := FromGraph.level_linear B (ne_of_eq_of_ne hbc hc)
  let G := fun w : D × ℝ => (w.1,F w)
  have hG : ContDiffAt ℝ k G (x,a) := contDiffAt_fst.prodMk smooth
  have dG : HasFDerivAt G (L : (D × ℝ) →L[ℝ] (D × ℝ)) (x,a) := by
    rw [hL]
    exact (ContinuousLinearMap.fst ℝ D ℝ).hasFDerivAt.prodMk hB
  let H := hG.localInverse (f' := L) dG hk
  have eq : G (x,a) = (x,0) := Prod.ext rfl hz
  have hH : ContDiffAt ℝ k H (x,0) := eq ▸ hG.to_localInverse (f' := L) dG hk
  have h₀ : H (x,0) = (x,a) := eq ▸ hG.localInverse_apply_image (f' := L) dG hk
  have near : ∀ᶠ w in 𝓝 (x,a), H (G w) = w :=
    (hG.hasStrictFDerivAt' dG hk).eventually_left_inverse
  have graph : ContDiffAt ℝ k (fun z : D => (z,(0:ℝ))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  refine ⟨fun z => (H (z,0)).2, (hH.comp x graph).snd, congrArg Prod.snd h₀, ?_⟩
  filter_upwards [near] with z h
  intro zero
  rw [show G z = (z.1,0) from Prod.ext rfl zero] at h
  exact congrArg Prod.snd h

/-- Eliminate the stationary label first. Because the label
derivative of F vanishes there, eliminating it preserves the time
derivative. The second scalar inverse therefore gives the time. -/
theorem contact_regularity {F G : (D × ℝ) × ℝ → ℝ} {T A : D → ℝ} {x : D}
    {d q : ℝ} (hk : 1 ≤ k)
    (hT : ContinuousAt T x) (hA : ContinuousAt A x)
    (eq : ∀ᶠ z in 𝓝 x, F ((z,T z),A z) = 0 ∧ G ((z,T z),A z) = 0)
    (hf : ContDiffAt ℝ k F ((x,T x),A x)) (hg : ContDiffAt ℝ k G ((x,T x),A x))
    (ht : HasDerivAt (fun r => F ((x,r),A x)) d (T x)) (hd : d ≠ 0)
    (ha : HasDerivAt (fun r => F ((x,T x),r)) 0 (A x))
    (haa : HasDerivAt (fun r => G ((x,T x),r)) q (A x)) (hq : q ≠ 0) :
    ContDiffAt ℝ k T x ∧ ContDiffAt ℝ k A x := by
  obtain ⟨f,cf,f₀,near⟩ := implicit_zero hk hg haa hq eq.self_of_nhds.2
  have base : ContinuousAt (fun z => (z,T z)) x := continuousAt_id.prodMk hT
  have graph : ContinuousAt (fun z => ((z,T z),A z)) x := base.prodMk hA
  have localEq : (fun z => f (z,T z)) =ᶠ[𝓝 x] A := by
    filter_upwards [eq,graph.eventually near] with z hz h
    exact h hz.2
  let P := fun z : D × ℝ => F (z,f z)
  have smooth : ContDiffAt ℝ k P (x,T x) := by
    have hf' : ContDiffAt ℝ k F ((x,T x),f (x,T x)) := by rwa [f₀]
    exact hf'.comp (x,T x) (contDiffAt_id.prodMk cf)
  let L := fderiv ℝ F ((x,T x),A x)
  have hL : HasFDerivAt F L ((x,T x),A x) := (hf.differentiableAt hk).hasFDerivAt
  have vertical (t : ℝ) : HasDerivAt (fun r : ℝ => (x,r)) (0,1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have el : L ((0,1),0) = d :=
    (hL.comp_hasDerivAt (T x) ((vertical _).prodMk (hasDerivAt_const _ (A x)))).unique ht
  have ea : L (0,1) = 0 :=
    (hL.comp_hasDerivAt (A x)
      ((hasDerivAt_const _ (x,T x)).prodMk (hasDerivAt_id' _))).unique ha
  let v := fderiv ℝ f (x,T x) (0,1)
  have ep : L ((0,1),v) = d := by
    have h : (((0,1),v) : (D × ℝ) × ℝ) = ((0,1),0) + v • (0,1) := by
      apply Prod.ext <;> simp
    rw [h,map_add,map_smul,ea,smul_zero,add_zero,el]
  have df : HasDerivAt (fun r => f (x,r)) v (T x) :=
    (cf.differentiableAt hk).hasFDerivAt.comp_hasDerivAt _ (vertical _)
  have hL' : HasFDerivAt F L ((x,T x),f (x,T x)) := by rwa [f₀]
  have dp : HasDerivAt (fun r => P (x,r)) d (T x) := by
    rw [← ep]
    exact hL'.comp_hasDerivAt (f := fun r => ((x,r),f (x,r))) (T x) ((vertical _).prodMk df)
  have zero : ∀ᶠ z in 𝓝 x, P (z,T z) = 0 := by
    filter_upwards [eq,localEq] with z hz he
    exact (congrArg (fun a => F ((z,T z),a)) he).trans hz.1
  obtain ⟨g,cg,_,near'⟩ := implicit_zero hk smooth dp hd zero.self_of_nhds
  have ct : ContDiffAt ℝ k T x := by
    apply cg.congr_of_eventuallyEq
    filter_upwards [zero,base.eventually near'] with z hz h
    exact (h hz).symm
  exact ⟨ct,(cf.comp x (contDiffAt_id.prodMk ct)).congr_of_eventuallyEq localEq.symm⟩

end Implicit

namespace Strip
variable {Y : Type*} (S : Strip Y) {y : Y} {a : ℝ}

/-- A time derivative of an ambient extension at the upper endpoint
is bounded away from zero by the interior estimate alone. -/
theorem top_compression {d : ℝ} (ha : a ∈ S.labels)
    (hd : HasDerivAt (fun t => S.J t y a) d (S.top y)) : d ≤ -S.c := by
  have lim := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE _)
  apply le_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT (S.ordered y)] with t ht
  rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr ht.2)]
  linarith only [(S.increment (Ioo_subset_Icc_self ht) (S.top_mem y) ht.2.le ha).1]

/-- The selected top label. -/
def topLabel (y : Y) := S.A (S.top y) y

theorem label_distance (ha : a ∈ S.labels) :
    S.κ * |S.topLabel y - a| ≤ |S.Ja (S.top y) y a| := by
  have h := FromGraph.branch_lower
    (fun p hp => (S.label y _ (S.top_mem y) p hp).2.1)
    (fun p hp => (S.label y _ (S.top_mem y) p hp).2.2.1) (S.A_mem (S.top_mem y)) ha
  rwa [S.stationary (S.top_mem y),zero_sub,abs_neg] at h

section Regularity
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {k : WithTop ℕ∞}

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem continuous_topLabel (hT : ContinuousAt S.top y)
    (ha : ContinuousAt (fun z : (Y × ℝ) × ℝ => S.Ja z.1.2 z.1.1 z.2)
      ((y,S.top y),S.topLabel y)) : ContinuousAt S.topLabel y := by
  have cont : ContinuousAt (fun z => S.Ja (S.top z) z (S.topLabel y)) y :=
    ha.comp (f := fun z => ((z,S.top z),S.topLabel y)) (x := y)
      ((continuousAt_id.prodMk hT).prodMk continuousAt_const)
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ,hd,small⟩ := Metric.continuousAt_iff.mp cont (S.κ*ε) (mul_pos S.curvature he)
  refine ⟨δ,hd,?_⟩
  intro z hz
  have h := small hz
  rw [Real.dist_eq,show S.Ja (S.top y) y (S.topLabel y) = 0 from
    S.stationary (S.top_mem y),sub_zero] at h
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left ((S.label_distance (y := z) (S.A_mem (S.top_mem y))).trans_lt h)
    S.curvature.le

/-- Once all fibers are covered and the upper graph is continuous,
the regularity of the two ambient jets J and Ja passes to the time
and label of the contacts. No regularity of either selector is input
beyond continuity of the upper time. -/
theorem top_regular (hk : 1 ≤ k) (hT : ContinuousAt S.top y)
    (touch : ∀ᶠ z in 𝓝 y, ∃ p ∈ S.labels, S.J (S.top z) z p = 0 ∧
      ∀ q ∈ S.labels, 0 ≤ S.J (S.top z) z q)
    (hJ : ContDiffAt ℝ k (fun z : (Y × ℝ) × ℝ => S.J z.1.2 z.1.1 z.2)
      ((y,S.top y),S.topLabel y))
    (ha : ContDiffAt ℝ k (fun z : (Y × ℝ) × ℝ => S.Ja z.1.2 z.1.1 z.2)
      ((y,S.top y),S.topLabel y)) :
    ContDiffAt ℝ k S.top y ∧ ContDiffAt ℝ k S.topLabel y := by
  have eq : ∀ᶠ z in 𝓝 y, S.J (S.top z) z (S.topLabel z) = 0 ∧
      S.Ja (S.top z) z (S.topLabel z) = 0 := by
    filter_upwards [touch] with z hz
    obtain ⟨p,hp,he,hpos⟩ := hz
    exact ⟨le_antisymm ((S.minimum (S.top_mem z) hp).trans_eq he)
      (hpos _ (S.A_mem (S.top_mem z))),S.stationary (S.top_mem z)⟩
  have ht : DifferentiableAt ℝ (fun t => S.J t y (S.topLabel y)) (S.top y) :=
    (hJ.differentiableAt hk).comp (S.top y) (f := fun t => ((y,t),S.topLabel y))
      ((differentiableAt_const _).prodMk differentiableAt_id |>.prodMk (differentiableAt_const _))
  have mem : S.topLabel y ∈ S.labels := S.A_mem (S.top_mem y)
  have hneg := (S.top_compression (y := y) mem ht.hasDerivAt).trans_lt (neg_neg_of_pos S.rate)
  obtain ⟨hd,hdd,low,_⟩ := S.label y _ (S.top_mem y) _ mem
  rw [eq.self_of_nhds.2] at hd
  exact contact_regularity hk hT (S.continuous_topLabel hT ha.continuousAt)
    eq hJ ha ht.hasDerivAt hneg.ne hd hdd (S.curvature.trans_le low).ne'

end Regularity
end Strip

/-!
## Quantitative separation of contacts on different last slices

Use the sine coordinates zᵢ = sin yᵢ on the well with positive cosines.
The clock height there is a sum of two translates of sqrt(1-zᵢ²)
and an affine function. Its second derivative has a definite sign in
these coordinates. This gives a direct proof of the comparison bound
between contacts, without a phase shift or a choice of angular lifts.
-/
open Cusp.FullCover
namespace Well

def cap (z : ℝ) := Real.sqrt (1-z^2)
def capSlope (z : ℝ) := -z/cap z
def capCurvature (z : ℝ) := -1/(cap z)^3

theorem cap_pos {z : ℝ} (h : |z| < 1) : 0 < cap z := by
  apply Real.sqrt_pos.mpr
  nlinarith only [h,sq_abs z, abs_nonneg z]

theorem cap_le_one (z : ℝ) : cap z ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))

theorem cap_sq {z : ℝ} (h : |z| < 1) : (cap z)^2 = 1-z^2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (cap_pos h)).le

theorem cap_deriv {z : ℝ} (h : |z| < 1) : HasDerivAt cap (capSlope z) z := by
  have hz := Real.sqrt_pos.mp (cap_pos h)
  have d := (((hasDerivAt_id' z).pow 2).const_sub 1).sqrt hz.ne'
  convert d using 1
  dsimp [capSlope, cap]
  norm_num
  ring

theorem slope_deriv {z : ℝ} (h : |z| < 1) : HasDerivAt capSlope (capCurvature z) z := by
  have hz := (cap_pos h).ne'
  have d := (hasDerivAt_id' z).neg.div (cap_deriv h) hz
  convert d using 1
  dsimp only [capCurvature,capSlope]
  field_simp
  linarith only [congrArg (fun w => w * (cap z)^3) (cap_sq h)]

theorem cap_curvature {z : ℝ} (h : |z| < 1) : capCurvature z ≤ -1 := by
  have hc := cap_pos h
  have h₁ := pow_le_one₀ hc.le (cap_le_one z) (n := 3)
  rw [capCurvature, div_le_iff₀ (pow_pos hc 3)]
  linarith only [h₁]

abbrev Z := ℝ × ℝ
abbrev Space := ℝ × Z

def coords (y : Angles) : Z := (Real.sin (y 0),Real.sin (y 1))

/-- Leave a fixed margin before the singularity of the sine chart. -/
def inWell (z : Z) : Prop := |z.1| < 99/100 ∧ |z.2| < 99/100

theorem inWell.left {z : Z} (h : inWell z) : |z.1| < 1 := h.1.trans (by norm_num)
theorem inWell.right {z : Z} (h : inWell z) : |z.2| < 1 := h.2.trans (by norm_num)

def H (κ s : ℝ) (p : Slope) (z : Z) :=
  s * (1 + -κ * ((1-cap z.1)+(1-cap z.2)) + (p 0*z.1 + p 1*z.2))

def point (κ s : ℝ) (p : Slope) (z : Z) : Space := (H κ s p z,z)

def dH (κ s : ℝ) (p : Slope) (z d : Z) :=
  s * (κ * (capSlope z.1*d.1 + capSlope z.2*d.2) + (p 0*d.1 + p 1*d.2))

def ddH (κ s : ℝ) (z d : Z) :=
  s * κ * (capCurvature z.1*d.1^2 + capCurvature z.2*d.2^2)

def tangent (κ s : ℝ) (p : Slope) (z d : Z) : Space := (dH κ s p z d,d)
def axis : Space := (1,0)
def seg (x d : Z) (u : ℝ) : Z := (x.1 + u*d.1,x.2 + u*d.2)

variable {κ s u : ℝ} {p : Slope} {x z d : Z} {y : Angles}

theorem seg_deriv (x d : Z) (u : ℝ) : HasDerivAt (seg x d) d u := by
  have a : HasDerivAt (fun v => x.1 + v*d.1) d.1 u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const d.1).const_add x.1
  have b : HasDerivAt (fun v => x.2 + v*d.2) d.2 u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const d.2).const_add x.2
  exact a.prodMk b

theorem seg_inside (hx : inWell x) (hz : inWell z) (hu : u ∈ Icc (0:ℝ) 1) :
    inWell (seg x (z-x) u) := by
  have aux {a b : ℝ} (ha : |a| < 99/100) (hb : |b| < 99/100) : |a+u*(b-a)| < 99/100 := by
    have h : a + u*(b-a) = (1-u) • a + u • b := by simp only [smul_eq_mul]; ring
    rw [h,abs_lt]
    exact (convex_Ioo (𝕜 := ℝ) (-(99/100)) (99/100)) (abs_lt.mp ha) (abs_lt.mp hb)
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)
  exact ⟨aux hx.1 hz.1,aux hx.2 hz.2⟩

theorem inside (hy : ∀ i, 1/5 ≤ Real.cos (y i)) : inWell (coords y) := by
  have h (i : Fin 2) : |Real.sin (y i)| < 99/100 := by
    nlinarith only [Real.sin_sq_add_cos_sq (y i),hy i,sq_abs (Real.sin (y i))]
  exact ⟨h 0,h 1⟩

theorem height_eq (κ : ℝ) (s : Slope → ℝ) (p : Slope)
    (hy : ∀ i, 1/5 ≤ Real.cos (y i)) :
    H κ (s p) p (coords y) = height (qCos κ) vSin s p y := by
  have h (i : Fin 2) : cap (Real.sin (y i)) = Real.cos (y i) := by
    rw [cap,show 1 - Real.sin (y i)^2 = Real.cos (y i)^2 by
      linarith only [Real.sin_sq_add_cos_sq (y i)], Real.sqrt_sq (by linarith only [hy i])]
  simp only [H,coords,h,height,rate,qCos,dot,vSin_apply]

theorem H_deriv (κ s : ℝ) (p : Slope) (hi : inWell (seg x d u)) :
    HasDerivAt (fun v => H κ s p (seg x d v)) (dH κ s p (seg x d u) d) u := by
  have a : HasDerivAt (fun v => (seg x d v).1) d.1 u := (seg_deriv x d u).fst
  have b : HasDerivAt (fun v => (seg x d v).2) d.2 u := (seg_deriv x d u).snd
  have c₁ := ((cap_deriv hi.left).comp u a).const_sub 1
  have c₂ := ((cap_deriv hi.right).comp u b).const_sub 1
  have c := ((((c₁.add c₂).const_mul (-κ)).const_add 1).add
    ((a.const_mul (p 0)).add (b.const_mul (p 1)))).const_mul s
  convert c using 1
  dsimp only [dH]
  ring

theorem dH_deriv (κ s : ℝ) (p : Slope) (hi : inWell (seg x d u)) :
    HasDerivAt (fun v => dH κ s p (seg x d v) d) (ddH κ s (seg x d u) d) u := by
  have a := ((slope_deriv hi.left).comp u (seg_deriv x d u).fst).mul_const d.1
  have b := ((slope_deriv hi.right).comp u (seg_deriv x d u).snd).mul_const d.2
  have c := (((a.add b).const_mul κ).add_const (p 0*d.1 + p 1*d.2)).const_mul s
  convert c using 1
  dsimp only [ddH]
  ring

theorem height_concave (d : Z) (hκ : 0 < κ) (hs : 0 < s) (hz : inWell z) :
    ddH κ s z d ≤ -(s * κ) * (d.1^2+d.2^2) := by
  unfold ddH
  rw [neg_mul, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hs hκ).le
  linarith only [mul_le_mul_of_nonneg_right (cap_curvature hz.left) (sq_nonneg d.1),
    mul_le_mul_of_nonneg_right (cap_curvature hz.right) (sq_nonneg d.2)]

variable {M : Space → ℝ} {μ η : ℝ}

/-- Quantitative input from the regular strip estimates. The Hessian
here is the ambient Hessian of the minimum spacing, applied twice to
one tangent *vector*. It does not contain any derivative of this
vector, hence does not account for the curvature of the top. -/
structure Jet (M : Space → ℝ) (κ s μ η : ℝ) (p : Slope) (z : Z) : Prop where
  first : DifferentiableAt ℝ M (point κ s p z)
  second : DifferentiableAt ℝ (fderiv ℝ M) (point κ s p z)
  compression : fderiv ℝ M (point κ s p z) axis ≤ -μ
  hessian : ∀ d : Z, -(η*(d.1^2+d.2^2)) ≤
    fderiv ℝ (fderiv ℝ M) (point κ s p z) (tangent κ s p z d) (tangent κ s p z d)

def value (M : Space → ℝ) (κ s : ℝ) (p : Slope) (x d : Z) (u : ℝ) :=
  M (point κ s p (seg x d u))

def slope (M : Space → ℝ) (κ s : ℝ) (p : Slope) (x d : Z) (u : ℝ) :=
  fderiv ℝ M (point κ s p (seg x d u)) (tangent κ s p (seg x d u) d)

def curvature (M : Space → ℝ) (κ s : ℝ) (p : Slope) (x d : Z) (u : ℝ) :=
  let z := seg x d u
  let V := tangent κ s p z d
  fderiv ℝ (fderiv ℝ M) (point κ s p z) V V +
    ddH κ s z d * fderiv ℝ M (point κ s p z) axis

set_option maxHeartbeats 1100000 in
theorem derivatives (hi : inWell (seg x d u)) (h : Jet M κ s μ η p (seg x d u)) :
    HasDerivAt (value M κ s p x d) (slope M κ s p x d u) u ∧
      HasDerivAt (slope M κ s p x d) (curvature M κ s p x d u) u := by
  have dp : HasDerivAt (fun v => point κ s p (seg x d v))
      (tangent κ s p (seg x d u) d) u :=
    (H_deriv κ s p hi).prodMk (seg_deriv x d u)
  have dt : HasDerivAt (fun v => tangent κ s p (seg x d v) d)
      (ddH κ s (seg x d u) d • axis) u := by
    rw [show ddH κ s (seg x d u) d • axis = (ddH κ s (seg x d u) d,(0 : Z)) by
      simp [axis]]
    exact (dH_deriv κ s p hi).prodMk (hasDerivAt_const u d)
  refine ⟨h.first.hasFDerivAt.comp_hasDerivAt u dp,?_⟩
  have chain := (h.second.hasFDerivAt.comp_hasDerivAt u dp).clm_apply dt
  rw [map_smul,smul_eq_mul] at chain
  exact chain

theorem lower_curvature {σ : ℝ} (hi : inWell (seg x d u))
    (hκ : 0 < κ) (hσ : 0 < σ) (hs : σ ≤ s) (hμ : 0 < μ)
    (h : Jet M κ s μ η p (seg x d u)) :
    (μ * σ * κ - η) * (d.1^2+d.2^2) ≤ curvature M κ s p x d u := by
  have hh : ddH κ s (seg x d u) d ≤ -(σ * κ) * (d.1^2+d.2^2) :=
    (height_concave d hκ (hσ.trans_le hs) hi).trans (mul_le_mul_of_nonneg_right
      (neg_le_neg (mul_le_mul_of_nonneg_right hs hκ.le)) (by positivity))
  have hn : ddH κ s (seg x d u) d ≤ 0 := hh.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hσ hκ).le) (by positivity))
  have bound := (mul_le_mul_of_nonpos_right hh (neg_nonpos.mpr hμ.le)).trans
    (mul_le_mul_of_nonpos_left h.compression hn)
  dsimp only [curvature]
  linarith only [bound,h.hessian d]

@[simp] theorem zero_seg (x d : Z) : seg x d 0 = x := by simp [seg]
@[simp] theorem one_seg (x z : Z) : seg x (z-x) 1 = z := by simp [seg]

theorem segment_near (hx : inWell x) (d : Z) :
    ∀ᶠ u in 𝓝 (0:ℝ), inWell (seg x d u) := by
  have near : ContinuousAt (seg x d) 0 := (seg_deriv x d 0).continuousAt
  have h : inWell (seg x d 0) := by simpa only [zero_seg] using hx
  exact (near.fst.abs.eventually (gt_mem_nhds h.1)).and
    (near.snd.abs.eventually (gt_mem_nhds h.2))

set_option maxHeartbeats 1000000 in
theorem separation {σ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hs : σ ≤ s) (hμ : 0 < μ)
    (hx : inWell x) (hz : inWell z)
    (zero : M (point κ s p x) = 0)
    (pos : ∀ w, inWell w → 0 ≤ M (point κ s p w))
    (regular : ∀ w, inWell w → Jet M κ s μ η p w) :
    (μ * σ * κ - η) / 2 * ((z.1-x.1)^2+(z.2-x.2)^2) ≤ M (point κ s p z) := by
  let d := z-x
  let F := value M κ s p x d
  let D := slope M κ s p x d
  let G := curvature M κ s p x d
  have inside' (u : ℝ) (hu : u ∈ Icc 0 1) : inWell (seg x d u) :=
    seg_inside hx hz hu
  have jets (u : ℝ) (hu : u ∈ Icc 0 1) : HasDerivAt F (D u) u ∧ HasDerivAt D (G u) u :=
    derivatives (inside' u hu) (regular _ (inside' u hu))
  have h₀ : F 0 = 0 := by simpa only [F,value,zero_seg] using zero
  have h₁ : F 1 = M (point κ s p z) := by simp only [F,value,d,one_seg]
  have min : IsLocalMin F 0 := by
    filter_upwards [segment_near hx d] with u hu
    exact h₀.trans_le (pos _ hu)
  have crit : D 0 = 0 := min.hasDerivAt_eq_zero (jets 0 ⟨le_rfl,zero_le_one⟩).1
  have taylor := SquareRoot.taylor_upper (f := fun u => -F u) (g := fun u => -D u)
    (k := fun u => -G u) (M := -((μ * σ * κ - η)*(d.1^2+d.2^2))) zero_lt_one
    (fun u hu => (jets u hu).1.neg) (fun u hu => (jets u hu).2.neg)
    (fun u hu => neg_le_neg (lower_curvature (inside' _ (Ioo_subset_Icc_self hu))
      hκ hσ hs hμ (regular _ (inside' _ (Ioo_subset_Icc_self hu)))))
  simp only [h₀,h₁,crit] at taylor
  dsimp [d] at taylor
  linarith only [taylor]

end Well

/-- Spacings on the chosen last slices. M is a local C² extension of
the minimum spacing in the sine chart. Only its values on the graph
are used for comparison. Its time slope and ambient second derivative
are tested there. The chart need not extend around the full torus. -/
structure WellJets (κ η μ : ℝ) (s : Slope → ℝ) (c : Slope → Angles)
    (m : Slope → Angles → ℝ → ℝ) : Prop where
  touch : ∀ p, ‖p‖ ≤ κ → m p (c p) (height (qCos κ) vSin s p (c p)) = 0
  chart : ∀ p, ‖p‖ ≤ κ → ∃ M : Well.Space → ℝ,
    (∀ y : Angles, (∀ i, 1/5 ≤ Real.cos (y i)) →
      M (height (qCos κ) vSin s p y,Well.coords y) =
          m p y (height (qCos κ) vSin s p y)) ∧
    (∀ z, Well.inWell z → 0 ≤ M (Well.point κ (s p) p z)) ∧
    (∀ z, Well.inWell z → Well.Jet M κ (s p) μ η p z)

theorem well_separation {κ σ μ η : ℝ} {s : Slope → ℝ} {c : Slope → Angles}
    {m : Slope → Angles → ℝ → ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (hμ : 0 < μ)
    (small : η < μ * σ * κ) (lower : ∀ p, ‖p‖ ≤ κ → σ ≤ s p)
    (inside : ∀ p, ‖p‖ ≤ κ → ∀ i, 1/5 ≤ Real.cos (c p i))
    (jets : WellJets κ η μ s c m) :
    ∃ L > 0, ∀ p, ‖p‖ ≤ κ → ∀ r, ‖r‖ ≤ κ →
      ‖vSin (c p) - vSin (c r)‖ ^ 2 ≤ L * m p (c r) (height (qCos κ) vSin s p (c r)) := by
  have hc := half_pos (sub_pos.mpr small)
  refine ⟨((μ * σ * κ - η) / 2)⁻¹,inv_pos.mpr hc,?_⟩
  intro p hp r hr
  obtain ⟨M,chart,pos,jets'⟩ := jets.chart p hp
  have eq (v : Slope) (hv : ‖v‖ ≤ κ) :
      M (Well.point κ (s p) p (Well.coords (c v))) =
        m p (c v) (height (qCos κ) vSin s p (c v)) := by
    rw [Well.point, Well.height_eq κ s p (inside v hv)]
    exact chart (c v) (inside v hv)
  have bound := Well.separation hκ hσ (lower p hp) hμ (Well.inside (inside p hp))
    (Well.inside (inside r hr)) ((eq p hp).trans (jets.touch p hp)) pos jets'
  rw [le_inv_mul_iff₀ hc,norm_sub_rev,FullCover.norm_sq,← eq r hr]
  exact bound

namespace Well

/-- A uniform bound on the top slope in the sine chart. -/
theorem cap_slope_bound {z : ℝ} (hz : |z| < 99/100) : |capSlope z| ≤ 8 := by
  have hi : |z| < 1 := hz.trans (by norm_num)
  have low : 1/8 ≤ cap z := by
    nlinarith only [cap_pos hi,cap_sq hi,sq_abs z,hz,abs_nonneg z]
  rw [capSlope,abs_div,abs_neg,abs_of_pos (cap_pos hi), div_le_iff₀ (cap_pos hi)]
  linarith only [hi,low]

theorem slope_bound {κ s : ℝ} {p : Slope} {z : Z}
    (hκ : 0 < κ) (hs : 0 < s) (hp : ‖p‖ ≤ κ) (hz : inWell z) (d : Z) :
    |dH κ s p z d| ≤ (9 * s * κ) * (|d.1| + |d.2|) := by
  have h (i : Fin 2) : |p i| ≤ κ := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le p i).trans hp
  have h₁ := mul_le_mul_of_nonneg_right (cap_slope_bound hz.1) (abs_nonneg d.1)
  have h₂ := mul_le_mul_of_nonneg_right (cap_slope_bound hz.2) (abs_nonneg d.2)
  have h₃ := mul_le_mul_of_nonneg_right (h 0) (abs_nonneg d.1)
  have h₄ := mul_le_mul_of_nonneg_right (h 1) (abs_nonneg d.2)
  rw [dH,abs_mul,abs_of_pos hs]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hs.le)
  rw [abs_mul, abs_of_pos hκ]
  have hx := abs_add_le (capSlope z.1*d.1) (capSlope z.2*d.2)
  have hy := abs_add_le (p 0*d.1) (p 1*d.2)
  simp only [abs_mul] at hx hy
  have h₅ := mul_le_mul_of_nonneg_left (hx.trans (add_le_add h₁ h₂)) hκ.le
  have h₆ := hy.trans (add_le_add h₃ h₄)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₅ h₆) hs.le]

/-- Test the ambient Hessian in three blocks before inserting a top
slope. The time-time block may be O(1). Only the two mixed blocks
and the transverse block must be small. -/
structure Blocks (B : Space →L[ℝ] Space →L[ℝ] ℝ) (K ε : ℝ) : Prop where
  tt : |B axis axis| ≤ K
  ty : ∀ d : Z, |B axis (0,d)| ≤ ε*(|d.1|+|d.2|)
  yt : ∀ d : Z, |B (0,d) axis| ≤ ε*(|d.1|+|d.2|)
  yy : ∀ d : Z, |B (0,d) (0,d)| ≤ ε*(|d.1|+|d.2|)^2

set_option maxHeartbeats 1200000 in
theorem Blocks.bound {B : Space →L[ℝ] Space →L[ℝ] ℝ} {K ε R η : ℝ}
    (H : Blocks B K ε) (hk : 0 ≤ K) (he : 0 ≤ ε) (hr : 0 ≤ R)
    (small : 2 * (K*R^2 + 2*ε*R + ε) ≤ η) {u : ℝ} {d : Z}
    (hu : |u| ≤ R * (|d.1|+|d.2|)) :
    -(η*(d.1^2+d.2^2)) ≤ B (u,d) (u,d) := by
  let L := |d.1|+|d.2|
  have hl : 0 ≤ L := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hp : ((u,d) : Space) = u • axis + (0,d) := by
    simp [axis]
  have expand : B (u,d) (u,d) = u*(u * B axis axis) + u * B axis (0,d)
      + u * B (0,d) axis + B (0,d) (0,d) := by
    rw [hp]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have t : |u*(u * B axis axis)| ≤ R*L * (R*L*K) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul hu (mul_le_mul hu H.tt (abs_nonneg _) (mul_nonneg hr hl))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hr hl)
  have v : |u * B axis (0,d)| ≤ R*L * (ε * L) := by
    rw [abs_mul]
    exact mul_le_mul hu (H.ty d) (abs_nonneg _) (mul_nonneg hr hl)
  have w : |u * B (0,d) axis| ≤ R*L * (ε * L) := by
    rw [abs_mul]
    exact mul_le_mul hu (H.yt d) (abs_nonneg _) (mul_nonneg hr hl)
  have z : |B (0,d) (0,d)| ≤ ε*L^2 := H.yy d
  have hh : L^2 ≤ 2*(d.1^2+d.2^2) := by
    unfold L
    nlinarith only [sq_nonneg (|d.1|-|d.2|),sq_abs d.1,sq_abs d.2]
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ K*R^2 + 2*ε*R + ε by positivity)
  have hη := mul_le_mul_of_nonneg_right small (show 0 ≤ d.1^2+d.2^2 by positivity)
  rw [expand]
  linarith only [hh',hη,(abs_le.mp t).1,(abs_le.mp v).1,(abs_le.mp w).1,(abs_le.mp z).1]

theorem Jet.of_blocks {M : Space → ℝ} {κ s μ η K ε : ℝ} {p : Slope} {z : Z}
    (hκ : 0 < κ) (hs : 0 < s) (hp : ‖p‖ ≤ κ) (hz : inWell z)
    (hk : 0 ≤ K) (he : 0 ≤ ε)
    (small : 2*(K*(9*s*κ)^2 + 2*ε*(9*s*κ) + ε) ≤ η)
    (first : DifferentiableAt ℝ M (point κ s p z))
    (second : DifferentiableAt ℝ (fderiv ℝ M) (point κ s p z))
    (compression : fderiv ℝ M (point κ s p z) axis ≤ -μ)
    (blocks : Blocks (fderiv ℝ (fderiv ℝ M) (point κ s p z)) K ε) :
    Jet M κ s μ η p z :=
  ⟨first,second,compression,fun d => blocks.bound hk he (by positivity)
    small (slope_bound hκ hs hp hz d)⟩

end Well

end
end Cusp.FullLeaves

#print axioms Cusp.FullLeaves.well_separation
#print axioms Cusp.FullLeaves.Well.Jet.of_blocks
#print axioms Cusp.FullLeaves.Strip.top_regular
#print axioms Cusp.FullLeaves.Strip.spacing
#print axioms Cusp.FullLeaves.Strip.terminal_of_continuation
#print axioms Cusp.FullLeaves.Strip.tilted_sqrt
#print axioms Cusp.FullLeaves.Strip.joint_iff
