import FullCuspBridge
import CuspScale
import CubicDistance
import TerminalPosition

/-!
# A uniform physical tube about the moving minimum

Use the minimum of the spacing at each time, rather than freezing
the terminal label. The minimum is comparable to the time remaining.
Integrating the transverse-independent quadratic bounds in the label
then gives the linear plus cubic distance law. A lower spacing bound
at the two endpoints keeps the physical radius uniform over all cuts.
-/
namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian FullLeaves Chain SimpleWave StripNorm
open scoped Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : g.Geometry) (h : g.Covered)

/-- The endpoints belong to the inner strip, so this bound is available
from the annulus comparison on the larger amplitude chart. -/
def Margin (η : ℝ) : Prop :=
  ∀ i y, η ≤ g.P i 1 (g.H i y) y (-G.r) ∧ η ≤ g.P i 1 (g.H i y) y G.r

def A (y : Y 2) (t : ℝ) := (G.strip (pick h y)).A t y

def X (y : Y 2) (t : ℝ) := pos h 0 t y (G.A h y t)

def last (y : Y 2) : Set ℝ := Icc (T h y-g.d) (T h y)
def inside (y : Y 2) : Set ℝ := Ioo (T h y-g.d) (T h y)

variable {h} {y : Y 2} {t s a : ℝ}

theorem closed_label (ht : t ∈ last h y) : G.A h y t ∈ Icc (-G.r) G.r :=
  (G.strip (pick h y)).A_mem (y := y) (early h y t ht)

theorem interior_label (ht : t ∈ last h y) : G.A h y t ∈ Ioo (-G.r) G.r :=
  ((G.strip (pick h y)).A_root (y := y) (early h y t ht)).1

theorem spacing_formula (ht : t ∈ last h y) (ha : a ∈ Icc (-G.r) G.r) (j : ℕ) :
    pos h j t y a = g.P (pick h y) j t y a :=
  pos_eq h j y t (early h y t ht) a (Ioo_subset_Icc_self (G.restrict ha))

theorem terminal_zero (h : g.Covered) (y : Y 2) :
    G.reduced (pick h y) y (T h y) = 0 := by
  obtain ⟨x,hx,hz⟩ := pick_zero h y
  exact G.reduced_contact (pick h y) y x hx hz

theorem final_mem (h : g.Covered) (y : Y 2) : T h y ∈ last h y :=
  ⟨sub_le_self _ g.depth.le,le_rfl⟩

theorem end_label (h : g.Covered) (y : Y 2) : G.A h y (T h y) = (chart h).center y := by
  have ha := G.closed_label (final_mem h y)
  apply (chart h).unique y _ (Ioo_subset_Icc_self (G.restrict ha))
  exact (G.spacing_formula (final_mem h y) ha 1).trans (G.terminal_zero h y)

theorem end_position (h : g.Covered) (y : Y 2) : G.X h y (T h y) = (chart h).location y := by
  rw [X,G.end_label]
  rfl

theorem minimal (ht : t ∈ last h y) (ha : a ∈ Icc (-G.r) G.r) :
    pos h 1 t y (G.A h y t) ≤ pos h 1 t y a ∧
      (pos h 1 t y a = pos h 1 t y (G.A h y t) ↔ a = G.A h y t) := by
  rw [G.spacing_formula ht (G.closed_label ht),G.spacing_formula ht ha]
  exact ⟨(G.strip (pick h y)).minimum (y := y) (early h y t ht) ha,
    (G.strip (pick h y)).minimum_iff (y := y) (early h y t ht) ha⟩

theorem moving_rate (ht : t ∈ last h y) :
    G.a * (T h y-t) ≤ G.reduced (pick h y) y t ∧
    G.reduced (pick h y) y t ≤ G.B * (T h y-t) := by
  have z := G.terminal_zero h y
  have p := (G.strip (pick h y)).m_increment (early h y t ht)
    ((G.strip (pick h y)).top_mem y) ht.2
  change (G.strip (pick h y)).m ((G.strip (pick h y)).top y) y = 0 at z
  rw [z,sub_zero] at p
  exact p

theorem quadratic_bounds (ht : t ∈ last h y) (ha : a ∈ Icc (-G.r) G.r) :
    G.k/2*(a-G.A h y t)^2 + G.a*(T h y-t) ≤ pos h 1 t y a ∧
    pos h 1 t y a ≤ G.K/2*(a-G.A h y t)^2 + G.B*(T h y-t) := by
  have q := (G.strip (pick h y)).quadratic (y := y) (early h y t ht) (a := a) ha
  rw [G.spacing_formula ht ha]
  rw [add_comm (G.k/2*_ ),add_comm (G.K/2*_)]
  exact ⟨(add_le_add (G.moving_rate ht).1 (le_refl _)).trans q.1,
    q.2.trans (add_le_add (G.moving_rate ht).2 (le_refl _))⟩

theorem position_change (ht : t ∈ last h y) (ha : a ∈ Icc (-G.r) G.r) :
    G.k/2/3*|a-G.A h y t|^3 + G.a*(T h y-t)*|a-G.A h y t| ≤
      |pos h 0 t y a-G.X h y t| ∧
    |pos h 0 t y a-G.X h y t| ≤
      G.K/2/3*|a-G.A h y t|^3 + G.B*(T h y-t)*|a-G.A h y t| :=
  cubic_distance (f := pos h 0 t y) (G.closed_label ht)
    (fun z hz => ⟨pos h 1 t y z,axial_p h 0 (by decide) y t ht z (G.restrict hz),
      G.quadratic_bounds ht hz⟩)
    a ha (half_pos G.convex).le (mul_nonneg G.slow.le (sub_nonneg.mpr ht.2))


theorem A_lip (ht : t ∈ last h y) (hs : s ∈ last h y) :
    |G.A h y t - G.A h y s| ≤ (g.C/G.k)*|t-s| := by
  let i := pick h y
  have dt := early h y t ht
  have ds := early h y s hs
  have lower := FromGraph.branch_lower
    (fun u hu => g.pjet i 2 (by decide) y t dt u (G.restrict hu))
    (fun u hu => (G.bend i y t dt u hu).1) (G.closed_label ht) (G.closed_label hs)
  have root (u) (hu : u ∈ last h y) : g.P i 2 u y (G.A h y u) = 0 :=
    (G.strip i).stationary (y := y) (early h y u hu)
  have limit := g.lipP i 2 (by decide) y _ (Ioo_subset_Icc_self (G.restrict (G.closed_label hs)))
    t dt s ds
  rw [Real.dist_eq,Real.dist_eq,root s hs,sub_zero] at limit
  rw [root t ht,zero_sub,abs_neg] at lower
  rw [div_mul_eq_mul_div,le_div_iff₀ G.convex,mul_comm _ G.k]
  exact lower.trans limit

def speed : ℝ := g.C*(g.C/G.k)+g.C

theorem speed_pos : 0 < G.speed := by
  have := g.bound
  have := G.convex
  unfold speed
  positivity

theorem K_pos (h : g.Covered) : 0 < G.K := by
  let y : Y 2 := 0
  exact G.convex.trans_le ((G.bend (pick h y) y _ (early h y _ (final_mem h y))
    0 (G.strip (pick h y)).zero_mem).1.trans
      (G.bend (pick h y) y _ (early h y _ (final_mem h y)) 0 (G.strip (pick h y)).zero_mem).2)

private theorem X_lip_from_before (ht : t ∈ inside h y) (hs : s ∈ last h y) :
    |G.X h y t - G.X h y s| ≤ G.speed * |t-s| := by
  let i := pick h y
  have tc : t ∈ last h y := Ioo_subset_Icc_self ht
  have dt := early h y t tc
  have ds := early h y s hs
  have at' := G.closed_label tc
  have as' := G.closed_label hs
  have shift (x z) (hx : x ∈ Icc (-G.r) G.r) (hz : z ∈ Icc (-G.r) G.r) (hord : x < z) :
      |g.P i 0 t y z - g.P i 0 t y x| ≤ g.C * |z-x| := by
    obtain ⟨u,hu,he⟩ := FromGraph.branch_secant
      (fun u hu => g.pjet i 0 (by decide) y t dt u (G.restrict hu)) hx hz hord
    rw [he,abs_mul,abs_of_pos (g.positive i y t (Ioo_subset_Ico_self (late h y t ht))
      u (Ioo_subset_Icc_self (G.restrict hu)))]
    exact mul_le_mul_of_nonneg_right (g.first _ _ _ (late h y t ht) u (G.restrict hu)).1
      (abs_nonneg _)
  have spatial : |g.P i 0 t y (G.A h y t) - g.P i 0 t y (G.A h y s)| ≤
      g.C*|G.A h y t-G.A h y s| := by
    rcases lt_trichotomy (G.A h y t) (G.A h y s) with hlt|he|hlt
    · rw [abs_sub_comm,abs_sub_comm (G.A h y t)]
      exact shift _ _ at' as' hlt
    · simp [he]
    · exact shift _ _ as' at' hlt
  have temp := g.lipP i 0 (by decide) y _ (Ioo_subset_Icc_self (G.restrict as')) t dt s ds
  rw [Real.dist_eq,Real.dist_eq] at temp
  rw [X,X,G.spacing_formula tc at',G.spacing_formula hs as',speed,add_mul,mul_assoc]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (spatial.trans (mul_le_mul_of_nonneg_left (G.A_lip tc hs) g.bound.le)) temp)

theorem X_lip (ht : t ∈ inside h y) (hs : s ∈ inside h y) :
    |G.X h y t - G.X h y s| ≤ G.speed * |t-s| :=
  G.X_lip_from_before ht (Ioo_subset_Icc_self hs)


variable {η : ℝ}

def duration (η : ℝ) : ℝ := min (g.d/2) (η/(2*G.B))

def radius (η : ℝ) : ℝ := G.k/2/3 * (Real.sqrt (η/G.K))^3

theorem duration_pos (hη : 0 < η) : 0 < G.duration η :=
  lt_min (half_pos g.depth) (div_pos hη (mul_pos two_pos G.fast))

theorem radius_pos (h : g.Covered) (hη : 0 < η) : 0 < G.radius η := by
  have := G.convex
  have := G.K_pos h
  unfold radius
  positivity

theorem near (ht : t ∈ Ico (T h y-G.duration η) (T h y)) : t ∈ inside h y :=
  ⟨(sub_lt_sub_left ((min_le_left _ _).trans_lt (half_lt_self g.depth)) _).trans_le ht.1,ht.2⟩

theorem X_lip_closed (ht : t ∈ Icc (T h y-G.duration η) (T h y))
    (hs : s ∈ Icc (T h y-G.duration η) (T h y)) :
    |G.X h y t-G.X h y s| ≤ G.speed * |t-s| := by
  rcases ht.2.eq_or_lt with rfl|ht'
  · rcases hs.2.eq_or_lt with rfl|hs'
    · simp
    · rw [abs_sub_comm,abs_sub_comm (T h y)]
      exact G.X_lip_from_before (G.near ⟨hs.1,hs'⟩) (final_mem h y)
  · exact G.X_lip_from_before (G.near ⟨ht.1,ht'⟩)
      ⟨(sub_le_sub_left ((min_le_left _ _).trans (half_le_self g.depth.le)) _).trans hs.1,hs.2⟩

private theorem endpoint_distance (ht : t ∈ Ico (T h y-G.duration η) (T h y))
    (ha : a ∈ Icc (-G.r) G.r) (edge : η ≤ g.P (pick h y) 1 (T h y) y a) :
    G.radius η ≤ |pos h 0 t y a-G.X h y t| := by
  have tc : t ∈ last h y := Ioo_subset_Icc_self (G.near ht)
  have drop : G.B*(T h y-t) ≤ η/2 := by
    have h₁ : T h y-t ≤ η/(2*G.B) := by
      apply le_trans _ (show G.duration η ≤ _ from min_le_right _ _)
      linarith only [ht.1]
    linarith only [(le_div_iff₀ (mul_pos two_pos G.fast)).mp h₁]
  have low : η ≤ pos h 1 t y a := by
    have inc := ((G.strip (pick h y)).increment (early h y t tc)
      ((G.strip (pick h y)).top_mem y) ht.2.le ha).1
    rw [G.spacing_formula tc ha]
    exact edge.trans (sub_nonneg.mp ((mul_nonneg G.slow.le (sub_nonneg.mpr ht.2.le)).trans inc))
  have sq : η/G.K ≤ (a-G.A h y t)^2 := by
    rw [div_le_iff₀ (G.K_pos h)]
    linarith only [drop,low,(G.quadratic_bounds tc ha).2]
  have far : Real.sqrt (η/G.K) ≤ |a-G.A h y t| := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt sq
  have hc := G.convex
  have hd := mul_nonneg (mul_nonneg G.slow.le (sub_nonneg.mpr ht.2.le))
    (abs_nonneg (a-G.A h y t))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) far 3)
    (by positivity : 0 ≤ G.k/2/3)).trans
      ((le_add_of_nonneg_right hd).trans (G.position_change tc ha).1)

theorem tube_inverse (edge : G.Margin η)
    (ht : t ∈ Ico (T h y-G.duration η) (T h y))
    {x : ℝ} (hx : |x-G.X h y t| ≤ G.radius η) :
    ∃ a ∈ Icc (-G.r) G.r, pos h 0 t y a = x := by
  have tc : t ∈ last h y := Ioo_subset_Icc_self (G.near ht)
  have ends := edge (pick h y) y
  have left : -G.r ∈ Icc (-G.r) G.r := left_mem_Icc.mpr (neg_le_self G.rad.le)
  have right : G.r ∈ Icc (-G.r) G.r := right_mem_Icc.mpr (neg_le_self G.rad.le)
  have lower := G.endpoint_distance ht left ends.1
  have upper := G.endpoint_distance ht right ends.2
  have mon : MonotoneOn (pos h 0 t y) (Icc (-G.r) G.r) :=
    (FromGraph.branch_strict (fun a ha =>
      axial_p h 0 (by decide) y t tc a (G.restrict ha))
      (fun a ha => (chart h).positive _ _ (Ioo_subset_Ico_self (G.near ht)) _
        (Ioo_subset_Icc_self (G.restrict ha)))).monotoneOn
  have mem := G.closed_label tc
  unfold X at hx lower upper
  rw [abs_of_nonpos (sub_nonpos.mpr (mon left mem mem.1))] at lower
  rw [abs_of_nonneg (sub_nonneg.mpr (mon mem right mem.2))] at upper
  apply intermediate_value_Icc (neg_le_self G.rad.le)
  · exact fun a ha => (axial_p h 0 (by decide) y t tc a (G.restrict ha)).continuousAt.continuousWithinAt
  · exact ⟨by linarith only [(abs_le.mp hx).1,lower],by linarith only [(abs_le.mp hx).2,upper]⟩


private theorem derivative_product (ht : t ∈ inside h y) (ha : a ∈ Icc (-G.r) G.r) :
    let J := pos h 1 t y a
    let D := ‖directional e (some 0) (field h) (event t (pos h 0 t y a) y)‖
    1/(‖g.ℓ‖+1) ≤ J*D ∧ J*D ≤ g.C := by
  have hw := G.restrict ha
  have eq := (chart h).scaled_axial y t ht a hw
  have norm : 1 ≤ ‖g.ℓ‖ * ‖state h 1 t y a‖ := by
    have hn : g.ℓ (state h 1 t y a) = 1 :=
      (chart h).normalization y t (Ioo_subset_Icc_self ht) a hw
    simpa only [hn,norm_one] using g.ℓ.le_opNorm (state h 1 t y a)
  refine ⟨le_trans ?_ eq.ge,eq.le.trans ((chart h).first y t ht a hw).2.1⟩
  rw [div_le_iff₀ (by positivity : 0 < ‖g.ℓ‖+1),mul_comm]
  exact norm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (norm_nonneg _))

def dx (h : g.Covered) (y : Y 2) (t x : ℝ) :=
  directional e (some 0) (field h) (event t x y)

def RateConstants (a b c d L C m M : ℝ) : Prop :=
  ∀ r t x D : ℝ, 0 ≤ r → 0 < t → 0 ≤ x → 0 ≤ D →
    a/3*r^3 + c*t*r ≤ x → x ≤ b/3*r^3 + d*t*r →
    L ≤ (b*r^2+d*t)*D → (a*r^2+c*t)*D ≤ C →
    m ≤ (t + x^((2:ℝ)/3))*D ∧ (t + x^((2:ℝ)/3))*D ≤ M

theorem estimates_of_scale (h : g.Covered) (edge : G.Margin η) {m M : ℝ}
    (sc : RateConstants (G.k/2) (G.K/2) G.a G.B (1/(‖g.ℓ‖+1)) g.C m M) :
    ∀ y, CuspBounds (T h y-G.duration η) (T h y) (G.radius η) m M (G.X h y) (dx h y) := by
  intro y t ht x hx
  obtain ⟨a,ha,rfl⟩ := G.tube_inverse edge ht hx
  have tc : t ∈ last h y := Ioo_subset_Icc_self (G.near ht)
  have q := G.quadratic_bounds tc ha
  have dist := G.position_change tc ha
  have product := G.derivative_product (G.near ht) ha
  let D := ‖dx h y t (pos h 0 t y a)‖
  have low := product.1.trans (mul_le_mul_of_nonneg_right q.2 (show 0 ≤ D from norm_nonneg _))
  have high := (mul_le_mul_of_nonneg_right q.1 (show 0 ≤ D from norm_nonneg _)).trans product.2
  rw [← sq_abs (a-G.A h y t)] at low high
  have scale := sc |a-G.A h y t| (T h y-t) |pos h 0 t y a-G.X h y t| D (abs_nonneg _)
    (sub_pos.mpr ht.2) (abs_nonneg _) (norm_nonneg _) dist.1 dist.2 low high
  have hp := add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2)
    (Real.rpow_nonneg (abs_nonneg (pos h 0 t y a-G.X h y t)) ((2:ℝ)/3))
  rw [div_le_iff₀ hp,le_div_iff₀ hp,mul_comm]
  exact scale


theorem estimates (h : g.Covered) (edge : G.Margin η) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ y,
      CuspBounds (T h y-G.duration η) (T h y) (G.radius η) m M (G.X h y) (dx h y) := by
  obtain ⟨m,M,hm,hM,sc⟩ := cusp_scale (half_pos G.convex) (half_pos (G.K_pos h))
    G.slow G.fast (by positivity : 0 < 1/(‖g.ℓ‖+1)) g.bound
  exact ⟨m,M,hm,hM,G.estimates_of_scale h edge sc⟩

theorem position_limit (h : g.Covered) (y : Y 2) :
    Tendsto (G.X h y) (𝓝[<] (T h y)) (𝓝 ((chart h).location y)) := by
  rw [← G.end_position h y,tendsto_iff_dist_tendsto_zero]
  have last_time : Tendsto (fun t : ℝ => t) (𝓝[<] (T h y)) (𝓝 (T h y)) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have lim : Tendsto (fun t => G.speed*|t-T h y|) (𝓝[<] (T h y)) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using
      ((last_time.sub_const (T h y)).abs.const_mul G.speed)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ lim
  · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (T h y) g.depth)] with t ht
    rw [Real.dist_eq]
    exact G.X_lip_from_before ht (final_mem h y)


/-- The moving minimum, its terminal point, the two physical derivative
bounds, and blowup at the fixed endpoint all refer to the same field.
The constants are simultaneous for every transverse position. -/
theorem uniform_tube (h : g.Covered) (hη : 0 < η) (edge : G.Margin η) :
    ∃ α ρ m M L : ℝ, 0 < α ∧ 0 < ρ ∧ 0 < m ∧ 0 < M ∧ 0 < L ∧
      ∀ y, G.X h y (T h y) = (chart h).location y ∧
      (∀ t ∈ Icc (T h y-α) (T h y), ∀ s ∈ Icc (T h y-α) (T h y),
        |G.X h y t-G.X h y s| ≤ L*|t-s|) ∧
      CuspBounds (T h y-α) (T h y) ρ m M (G.X h y)
        (fun t x => directional e (some 0) (field h) (event t x y)) ∧
      Tendsto (fun t => ‖directional e (some 0) (field h)
        (event t ((chart h).location y) y)‖) (𝓝[<] (T h y)) atTop ∧
      (∀ t ∈ Icc (T h y-α) (T h y), G.A h y t ∈ Ioo (-G.r) G.r ∧
        ∀ a ∈ Icc (-G.r) G.r, pos h 1 t y (G.A h y t) ≤ pos h 1 t y a ∧
          (pos h 1 t y a = pos h 1 t y (G.A h y t) ↔ a = G.A h y t)) := by
  obtain ⟨m,M,hm,hM,bounds⟩ := G.estimates h edge
  have hα := G.duration_pos hη
  have hρ := G.radius_pos h hη
  refine ⟨G.duration η,G.radius η,m,M,G.speed,hα,hρ,hm,hM,G.speed_pos,
    fun y => ⟨G.end_position h y,fun _ ht _ hs => G.X_lip_closed ht hs,bounds y,?_,?_⟩⟩
  · exact (fixed_blowup (sub_lt_self _ hα) hρ hm (bounds y)
      (fun _ ht _ hs => G.X_lip_closed (Ico_subset_Icc_self ht) (Ico_subset_Icc_self hs))
      (G.position_limit h y)).2
  · intro t ht
    have tc : t ∈ last h y :=
      ⟨(sub_le_sub_left ((min_le_left _ _).trans (half_le_self g.depth.le)) _).trans ht.1,ht.2⟩
    exact ⟨G.interior_label tc,fun _ ha => G.minimal tc ha⟩

end
end Cusp.FullAtlas.Cuts.Geometry

namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

theorem Matches.margin
    {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
    {k : FullAtlas.Cuts (Parameter δ) 2 E}
    (matched : Matches b c m k.toSeparate)
    (G : k.Geometry) (hr : G.r = g.win.r/2)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (tight : τ ≤ g.shapeTol)
    (small : ∀ i : Parameter δ, b.ξ J i ≤ min τ 1) :
    G.Margin (g.ref.lower*(g.win.r/2)^2/2) := by
  intro i y
  rw [matched.pos,matched.top,hr]
  have within : baseTime w x₀ τ ≤ (c i).H y := by
    linarith [((c i).frame_time hτ hT narrow y).1]
  have h := (c i).annulus (m i) hτ hT narrow tight (small i) y _ (right_mem_Icc.mpr within)
  have hw := g.win.radius
  have hs := g.win.small
  exact ⟨h _ ⟨by linarith,by linarith⟩ (by rw [abs_neg];exact le_abs_self _),
    h _ ⟨by linarith,by linarith⟩ (le_abs_self _)⟩
end
end Cusp.FullClock

#print axioms Cusp.FullAtlas.Cuts.Geometry.uniform_tube
#print axioms Cusp.FullClock.Matches.margin


namespace Cusp.FullAtlas.Cuts.Geometry

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E}

def TaylorBound (_G : g.Geometry) (D : ℝ) : Prop :=
  ∀ i t y a, |g.P i 4 t y a| ≤ D ∧ ‖g.Q i 2 t y a‖ ≤ D

end Cusp.FullAtlas.Cuts.Geometry

namespace Cusp.FullClock
open Set Filter Cartesian FullMixed SimpleWave Strip StripNorm Chain Branch FullCurrent
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}


theorem FrameData.high_bound (b : FrameData g N center radius τ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {δ : ℝ} {J : Init E}
      {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
      {k : FullAtlas.Cuts (Parameter δ) 2 E}, Matches b c m k.toSeparate →
      ∀ G : k.Geometry, G.TaylorBound B := by
  obtain ⟨C,hC,entries⟩ := b.entry_bound
  let π := FullShear.Aug.physical (E := E) (W := W)
  refine ⟨C+‖π‖*C,by positivity,?_⟩
  intro δ J c m k h G i t y a
  rw [h.pos,h.state]
  have p := entries (c i) (m i) (List.replicate 4 (some 0)) (by decide) t y a
  have q := entries (c i) (m i) (List.replicate 2 (some 0)) (by decide) t y a
  exact ⟨(norm_snd_le _).trans (p.trans (le_add_of_nonneg_right (by positivity))),
    (π.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((norm_fst_le _).trans ((norm_fst_le _).trans q)) (norm_nonneg _)).trans
      (le_add_of_nonneg_left hC.le))⟩

theorem Matches.high_bound
    {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
    {k : FullAtlas.Cuts (Parameter δ) 2 E}
    (matched : Matches b c m k.toSeparate) (G : k.Geometry) :
    ∃ B : ℝ, 0 < B ∧ G.TaylorBound B := by
  obtain ⟨C,hC,h⟩ := b.high_bound
  exact ⟨C,hC,h matched G⟩

end
end Cusp.FullClock

#print axioms Cusp.FullClock.FrameData.high_bound
