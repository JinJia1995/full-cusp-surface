import MHDFourCusp.Route
import MHDFourCusp.PlaneEquations

/-!
# Section 3. Weak derivatives on a complete ray

The interval of a ray can end at a wall. All quantitative hypotheses on
the differential equations below are imposed strictly before the endpoint.
The integral estimates, the automatic partition and the triangular wall
identity will give the bound at the endpoint in either representation.

We distinguish the bootstrap constant B for exterior derivatives from H
in the estimates of the differentiated coefficients within the strips.
The choice of B precedes H. Both are fixed before the amplitude ε.
-/
set_option autoImplicit false

namespace MHDFourCusp.WeakEstimate
open Set Filter Topology Wall MHD
open scoped ContDiff
noncomputable section

abbrev Track := Wall.Ray Family
abbrev Profile := Wall.Field State
abbrev Code := Option Family

/-- Local equations on the ray and its incoming charts. -/
structure Flow (P : Track) (U : Profile) (b : ℝ) (K : Set State) : Prop where
  physical : ∀ t ∈ Icc P.a P.b, PlaneEquations.SolutionAt b U (P.z t)
  smooth : ∀ t ∈ Icc P.a P.b, ∀ᶠ z in 𝓝 (P.z t), ContDiffAt ℝ ∞ U z
  states : ∀ t ∈ Icc P.a P.b, U (P.z t) ∈ K
  speeds : ∀ i, ∀ t ∈ Icc P.a P.b, P.speed i t = eigenvalue i (U (P.z t))
  ray : ∀ t ∈ Icc P.a P.b, HasDerivAt P.Y (P.speed P.j t) t
  chart : ∀ i, ∀ t ∈ P.region (some i),
    PlaneEquations.CharacteristicAt i U (P.X i) (P.q i t)
  chartSmooth : ∀ i, ∀ t ∈ P.region (some i), ContDiffAt ℝ ∞ (P.X i) (P.q i t)

/-- Pure time estimates inside a strip. These include the coefficient
bounds in the commutation lemma. The equation follows from the flow. -/
def Strip (P : Track) (U : Profile) (N p : ℕ) (H ε : ℝ) (i : Family) (t : ℝ) :=
  let X := P.X i
  let q := P.q i t
  Commuted.StripAt N H ε (ε^p) (PlaneEquations.amplitude i U X) (Interaction.spacing X)
    (PlaneEquations.gap i P.j U X)
    (fun k => PlaneEquations.linear i P.j k ∘ PlaneEquations.pulled U X)
    (fun k l => PlaneEquations.quadratic P.j k l ∘ PlaneEquations.pulled U X)
    (PlaneEquations.weak i U X) P.j q

/-- Data for one bootstrap interval. There is no terminal derivative
hypothesis, nor a lower bound for the spacing inside a strip. -/
structure Prior (P : Track) (U : Profile) (b : ℝ) (K : Set State) (N p : ℕ)
    (I B H L A δ ε : ℝ) : Prop extends Flow P U b K where
  length : P.b - P.a ≤ L/ε
  width : P.A = A
  margin : P.δ = δ
  initial : ∀ k, P.a ∈ P.region k → ∀ m ≤ N, |P.value mhd U m k P.a| ≤ I * ε^p
  outside : ∀ t ∈ P.region none, t < P.b → ∀ l k, k ≤ N →
    |spatial mhd l k U (P.z t)| ≤ B * ε^p
  inside : ∀ i, ∀ t ∈ P.region (some i), t < P.b → Strip P U N p H ε i t

variable {P : Track} {U : Profile} {b : ℝ} {K : Set State} {N p m : ℕ}
variable {I B H L A δ ε : ℝ} {i : Family} {t : ℝ}

theorem Flow.regular (h : Flow P U b K) (ht : t ∈ Icc P.a P.b) :
    Regular mhd U (P.z t) := by
  have hp := h.physical t ht
  exact mhd_regular hp.plane hp.admissible (h.smooth t ht)
    (hp.ambient.mono fun _ he => by rw [he,neg_add_cancel])

theorem Flow.incoming (h : Flow P U b K) (ht : t ∈ P.region (some i)) :
    Chart mhd i U (P.X i) (P.q i t) := by
  have hr := h.regular ht.1
  rw [← Ray.physical_point ht.2.1 ht.1] at hr
  have hc := h.chart i t ht
  have hd := (Interaction.graph_hasFDerivAt hc.diff).continuousAt
  filter_upwards [hd.eventually hr.near, hc.near] with q hq hq'
  exact ⟨hq'.diff,hq,hq'.flow.self_of_nhds⟩

theorem Flow.equation (h : Flow P U b K) (ht : t ∈ P.region (some i)) :
    Commuted.EquationAt (Interaction.spacing (P.X i))
      (PlaneEquations.gap i P.j U (P.X i)) (PlaneEquations.weak i U (P.X i) P.j)
      (PlaneEquations.weakSource i P.j U (P.X i)) (P.q i t) := by
  have hp := h.physical t ht.1
  have hs := (h.smooth t ht.1).self_of_nhds
  rw [← Ray.physical_point ht.2.1 ht.1] at hp hs
  exact (h.chart i t ht).transport hp ht.2.1.symm hs (h.chartSmooth i t ht)

theorem Flow.difference (h : Flow P U b K) (ht : t ∈ P.region (some i)) :
    PlaneEquations.gap i P.j U (P.X i) (P.q i t) = P.speed P.j t - P.speed i t := by
  rw [PlaneEquations.gap, PlaneEquations.pulled, Function.comp_apply,
    Ray.physical_point ht.2.1 ht.1, h.speeds _ t ht.1, h.speeds _ t ht.1]

theorem chart_time (f : Point → ℝ) (m : ℕ) : chartTime f m = Commuted.T m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chartTime, Commuted.T_succ, ih]
    rfl

theorem value_strip (U : Profile) (m : ℕ) (ht : t ∈ P.region (some i)) :
    P.value mhd U m (some i) t = Commuted.T m (PlaneEquations.weak i U (P.X i) P.j) (P.q i t) := by
  rw [Ray.value, chart_time, PlaneEquations.weak_eq ht.2.1.symm]
  rfl

/-- A single scalar bound for every exterior order and family. -/
def ExteriorConstant (K : Set State) (N : ℕ) (C : ℝ) : Prop :=
  ∀ j m, m ≤ N → ∀ U z, Regular mhd U z → U z ∈ K →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (∀ l k, k ≤ m → |spatial mhd l k U z| ≤ r) →
      |D mhd j (spatial mhd j m) U z| ≤ C * r^2

theorem exterior_constant (hK : IsCompact K) (hΩ : K ⊆ oblique) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ExteriorConstant K N C := by
  choose c hc hb using fun j (m : Fin (N+1)) => exterior_bound mhd j m.val hK hΩ
  let f : Family × Fin (N+1) → ℝ := fun q => c q.1 q.2
  have hn : ∀ q, 0 ≤ f q := fun _ => hc _ _
  refine ⟨∑ q, f q, Finset.sum_nonneg (fun _ _ => hn _), ?_⟩
  intro j m hm U z h hu r hr hs hw
  let l : Fin (N+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  exact (hb j l U z h hu r hr hs hw).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := f) (fun q _ => hn q) (Finset.mem_univ (j,l))) (sq_nonneg _))

/-- Size assumptions independent of the endpoint. -/
structure Size (p : ℕ) (I B H L A δ ε : ℝ) : Prop where
  order : 2 ≤ p
  init : 0 ≤ I
  exterior : 0 ≤ B
  strip : 0 ≤ H
  length : 0 ≤ L
  width : 0 < A
  gap : 0 < δ
  pos : 0 < ε
  small : ε ≤ 1
  product : B * ε^p ≤ 1

variable {C : ℝ} {s u : ℝ}

theorem Prior.outside_cost (h : Prior P U b K N p I B H L A δ ε)
    (sz : Size p I B H L A δ ε) (hc : 0 ≤ C) (he : ExteriorConstant K N C)
    (hm : m ≤ N) (hsu : s ≤ u) (hsub : Icc s u ⊆ P.region none) :
    |P.value mhd U m none u - P.value mhd U m none s| ≤
      C * B^2 * L * ε^(p+1) := by
  have hε := sz.pos
  have hL := sz.length
  have hB := sz.exterior
  rcases hsu.eq_or_lt with eq|hlt
  · subst u
    rw [sub_self, abs_zero]
    positivity
  let F := fun t => spatial mhd P.j m U (P.z t)
  let G := fun t => D mhd P.j (spatial mhd P.j m) U (P.z t)
  have hd (y : ℝ) (hy : y ∈ Icc s u) : HasDerivAt F (G y) y := by
    have ht := (hsub hy).1
    have hY := h.ray y ht
    rw [h.speeds _ _ ht] at hY
    have hf := Smooth.atPoint (smooth_spatial mhd P.j m) (h.regular ht)
    exact hf.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id' y).prodMk hY)
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope F G hlt
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hs' := (hsub (left_mem_Icc.mpr hsu)).1.1
  have hu' := (hsub (right_mem_Icc.mpr hsu)).1.2
  have hy0 := hsub (Ioo_subset_Icc_self hy)
  have hh : |G y| ≤ C * (B * ε^p)^2 :=
    he _ _ hm U _ (h.regular hy0.1) (h.states _ hy0.1) _ (by positivity) sz.product
      (fun l k hk => h.outside y hy0 (hy.2.trans_le hu') l k (hk.trans hm))
  rw [hy',abs_div,abs_of_pos (sub_pos.mpr hlt),div_le_iff₀ (sub_pos.mpr hlt)] at hh
  have ht := (sub_le_sub hu' hs').trans h.length
  have hpow := pow_le_pow_of_le_one hε.le sz.small
    (by have := sz.order; omega : p+1+1 ≤ p*2)
  refine hh.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
  rw [mul_pow, ← pow_mul]
  calc
    _ ≤ C * (B^2 * ε^(p+1+1)) * (L/ε) := by gcongr
    _ = _ := by rw [pow_succ ε (p+1)]; field_simp; ring

def stripCost (N : ℕ) (H A δ : ℝ) (m : ℕ) :=
  Commuted.transportCost H (Commuted.forcingCost N (Fintype.card Family) H) δ m * (2 * A / δ)

theorem Prior.inside_cost (h : Prior P U b K N p I B H L A δ ε)
    (sz : Size p I B H L A δ ε)
    (hm : m ≤ N) (hsu : s ≤ u) (hsub : Icc s u ⊆ P.region (some i)) :
    |P.value mhd U m (some i) u - P.value mhd U m (some i) s| ≤
      stripCost N H A δ m * ε^(p+1) := by
  have hs := hsub (left_mem_Icc.mpr hsu)
  have hu := hsub (right_mem_Icc.mpr hsu)
  have seg := P.segment i hs.2.1
  rw [h.margin] at seg
  have sc := Commuted.Scale.power sz.strip (Commuted.forcingCost_nonneg N
    (Fintype.card Family) sz.strip) sz.gap sz.pos.le sz.small (le_trans (by decide) sz.order)
  have hε := sz.pos
  rw [value_strip U m hu, value_strip U m hs, stripCost, mul_right_comm]
  have hsA := hs.2.2
  have huA := hu.2.2
  rw [h.width] at hsA huA
  refine seg.crossing_cost hsu (fun _ ht => (hsub ht).1) hsA huA
    (mul_nonneg (sc.transport_nonneg _) (by positivity)) ?_ ?_
  · intro y hy
    exact (Commuted.T_smooth m (h.equation (hsub hy)).smoothW).differentiableAt (by simp)
  · intro y hy
    have ht := hsub (Ioo_subset_Icc_self hy)
    have hh := h.inside i y ht (hy.2.trans_le hu.1.2)
    have hg : δ ≤ |PlaneEquations.gap i P.j U (P.X i) (P.q i y)| := by
      rw [h.difference ht]
      have hd := (seg.gap y ht.1).trans (le_abs_self _)
      rwa [abs_mul,seg.sign,one_mul] at hd
    rw [← h.difference ht,pow_succ']
    exact ((Commuted.StripAt.bounds hh sc hg).transport sc hm)

def pieceCost (N : ℕ) (C B H L A δ : ℝ) :=
  max (C * B^2 * L) (∑ m : Fin (N+1), |stripCost N H A δ m|)

theorem pieceCost_nonneg (N : ℕ) (C B H L A δ : ℝ) : 0 ≤ pieceCost N C B H L A δ :=
  (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (le_max_right _ _)

theorem Prior.piece (h : Prior P U b K N p I B H L A δ ε)
    (sz : Size p I B H L A δ ε) (hc : 0 ≤ C) (he : ExteriorConstant K N C)
    (hm : m ≤ N) (l : Code) (s u : ℝ) (hsu : s ≤ u) (hsub : Icc s u ⊆ P.region l) :
    |P.value mhd U m l u - P.value mhd U m l s| ≤ pieceCost N C B H L A δ * ε^(p+1) := by
  have hε := pow_nonneg sz.pos.le (p+1)
  cases l with
  | none =>
    exact (h.outside_cost sz hc he hm hsu hsub).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  | some i =>
    refine (h.inside_cost sz hm hsu hsub).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_trans ?_ (le_max_right _ _))) hε)
    exact Finset.single_le_sum (f := fun k : Fin (N+1) => |stripCost N H A δ k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨m,Nat.lt_succ_of_le hm⟩)

/-- At the very last point an incoming lower order may be needed on the
exterior side. This is the only use of a terminal bootstrap hypothesis.
It is discharged by induction on m below. -/
theorem Prior.walls (h : Prior P U b K N p I B H L A δ ε) (hm : m ≤ N)
    (hprev : P.b ∈ P.region none → ∀ l k, k < m → |spatial mhd l k U (P.z P.b)| ≤ B * ε^p) :
    Ray.Walls P mhd U K m (B * ε^p) where
  chart := fun _ _ _ ht => h.incoming ht
  states := fun _ ht => h.states _ ht.1
  lower := by
    intro t ht l k hk
    rcases ht.1.2.eq_or_lt with eq|lt
    · subst t
      exact hprev ht l k hk
    · exact h.outside _ ht lt l k (hk.le.trans hm)

/-- The constants here are chosen independently of all the data in the
bootstrap inequalities. The radius controls the state ball. -/
structure Uniform (N : ℕ) (K : Set State) (C W : ℝ) : Prop where
  ext_nn : 0 ≤ C
  wall_nn : 0 ≤ W
  exterior : ExteriorConstant K N C
  route : ∀ (m n power : ℕ) (x y A₀ B ε L : ℝ),
      m ≤ N → n ≤ 8 → 1 ≤ power → 0 ≤ A₀ → 0 ≤ B → 0 ≤ ε → ε ≤ 1 →
      B * ε^power ≤ 1 → 0 ≤ L → |x| ≤ A₀ * ε^power →
      Route (Change mhd K m (B * ε^power)) (L * ε^(power+1)) n x y →
      |y| ≤ (4^N)^8 * A₀ * ε^power +
        (4^N)^8 * (9 * L + 8 * (W * B^2)) * ε^(power+1)

theorem uniform :
    ∃ R : ℝ, 0 < R ∧ Metric.closedBall rest R ⊆ oblique ∧
      ∀ N, ∃ C W, Uniform N (Metric.closedBall rest R) C W := by
  obtain ⟨R,hr,hs,hN⟩ := mhd_wall_bound
  refine ⟨R,hr,hs,fun N => ?_⟩
  obtain ⟨C,hc,hC⟩ := exterior_constant (isCompact_closedBall rest R) hs N
  obtain ⟨W,hw,hW⟩ := hN N
  exact ⟨C,W,hc,hw,hC,hW⟩

def lead (N : ℕ) (I : ℝ) := (4^N)^8 * I
def error (N : ℕ) (C W B H L A δ : ℝ) :=
  (4^N)^8 * (9 * pieceCost N C B H L A δ + 8 * (W * B^2))

variable {W : ℝ} {k : Code}

/-- Sum the increments from the initial slice to an arbitrary point of
the upper graph without assuming that either endpoint is exterior. -/
theorem Prior.estimate (h : Prior P U b K N p I B H L A δ ε)
    (sz : Size p I B H L A δ ε) (hc : Uniform N K C W)
    (hm : m ≤ N) (hk : P.b ∈ P.region k)
    (hprev : P.b ∈ P.region none → ∀ l d, d < m → |spatial mhd l d U (P.z P.b)| ≤ B * ε^p) :
    |P.value mhd U m k P.b| ≤ lead N I * ε^p + error N C W B H L A δ * ε^(p+1) := by
  obtain ⟨code,n,hfirst,hn,hpath⟩ :=
    (h.walls hm hprev).route hk (h.piece sz hc.ext_nn hc.exterior hm)
  exact hc.route m n p _ _ I B ε _ hm (hn.trans (by decide))
    (le_trans (by decide) sz.order) sz.init sz.exterior sz.pos.le sz.small
    sz.product (pieceCost_nonneg _ _ _ _ _ _ _) (h.initial code hfirst _ hm) hpath

/-- Every exterior terminal point can also be approached along each of the
other families from the same slice. This is a geometric covering condition
on the prior development, independent of the size of the terminal traces. -/
def Covered (R : Set Track) : Prop :=
  ∀ P ∈ R, P.b ∈ P.region none → ∀ l, ∃ Q ∈ R,
    Q.j = l ∧ Q.z Q.b = P.z P.b ∧ Q.b ∈ Q.region none

/-- Closing the two weak-component bounds at the first possibly bad time.
Only the open past is used for the quantitative assumptions on the waves.
The terminal inequality for order m is obtained from all orders below m. -/
theorem close {R : Set Track} (cover : Covered R)
    (prior : ∀ P ∈ R, Prior P U b K N p I B H L A δ ε)
    (sz : Size p I B H L A δ ε) (hc : Uniform N K C W)
    (hbudget : lead N I + error N C W B H L A δ * ε < B) :
    ∀ m ≤ N, ∀ P ∈ R, ∀ k, P.b ∈ P.region k →
      |P.value mhd U m k P.b| ≤ lead N I * ε^p + error N C W B H L A δ * ε^(p+1) ∧
      |P.value mhd U m k P.b| < B * ε^p := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm P hp k hk
    have hprev (hout : P.b ∈ P.region none) (l : Family) (d : ℕ) (hd : d < m) :
        |spatial mhd l d U (P.z P.b)| ≤ B * ε^p := by
      obtain ⟨Q,hq,hj,hz,hend⟩ := cover P hp hout l
      rw [← hz,← hj]
      exact (ih d hd (hd.le.trans hm) Q hq none hend).2.le
    have h := (prior P hp).estimate sz hc hm hk hprev
    refine ⟨h,h.trans_lt ?_⟩
    rw [pow_succ', ← mul_assoc, ← add_mul]
    exact mul_lt_mul_of_pos_right hbudget (pow_pos sz.pos _)

/-- First choose B, then H, then the amplitude threshold. The same choice
works for all integer weak exponents p ≥ 2 if the entrance constants agree. -/
theorem threshold {D : ℝ} (hB : 0 ≤ B) (hgap : D < B) (E : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ε ≤ 1 ∧ (∀ p : ℕ, 1 ≤ p → B*ε^p ≤ 1) ∧ D + E*ε < B := by
  have h₁ : ∀ᶠ ε : ℝ in 𝓝 0, B*ε < 1 :=
    (continuous_const.mul continuous_id).continuousAt
      (gt_mem_nhds (show B*(0:ℝ) < 1 by simp))
  have h₂ : ∀ᶠ ε : ℝ in 𝓝 0, D + E*ε < B :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      (gt_mem_nhds (show D + E*(0:ℝ) < B by simpa))
  obtain ⟨ε₀,h₀,h⟩ := Metric.mem_nhds_iff.mp (h₁.and h₂)
  refine ⟨min 1 ε₀,lt_min zero_lt_one h₀,?_⟩
  intro ε he hx
  obtain ⟨hs,hx'⟩ := lt_min_iff.mp hx
  have hy : ε ∈ Metric.ball (0:ℝ) ε₀ := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he]
  have hz := h hy
  refine ⟨hs.le,fun p hp => ?_,hz.2⟩
  have hw := pow_le_pow_of_le_one he.le hs.le hp
  rw [pow_one] at hw
  exact (mul_le_mul_of_nonneg_left hw hB).trans hz.1.le

/-- Uniform improvement for every finite-order weak derivative from
the entrance data and the estimates in the open past. The result
includes both traces if the endpoint lies on a common wall. -/
theorem weak_bootstrap :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ oblique ∧
      ∀ (N : ℕ) (I B : ℝ), 0 ≤ I → lead N I < B →
      ∀ (H L A δ : ℝ), 0 ≤ H → 0 ≤ L → 0 < A → 0 < δ →
      ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ (p : ℕ) (ε b : ℝ) (U : Profile) (R : Set Track),
        2 ≤ p → 0 < ε → ε < ε₀ → Covered R →
        (∀ P ∈ R, Prior P U b (Metric.closedBall rest r) N p I B H L A δ ε) →
        ∀ m ≤ N, ∀ P ∈ R, ∀ k, P.b ∈ P.region k →
          |P.value mhd U m k P.b| ≤ lead N I * ε^p + C * ε^(p+1) ∧
          |P.value mhd U m k P.b| < B * ε^p := by
  obtain ⟨r,hr,hsub,hN⟩ := uniform
  refine ⟨r,hr,hsub,?_⟩
  intro N I B hi hb H L A δ hh hl ha hd
  obtain ⟨C,W,hc⟩ := hN N
  have hB : 0 ≤ B := le_trans (by unfold lead; positivity) hb.le
  let E := error N C W B H L A δ
  have hE : 0 ≤ E := by
    have hw := hc.wall_nn
    have cost := pieceCost_nonneg N C B H L A δ
    unfold E error
    positivity
  obtain ⟨ε₀,h₀,hsmall⟩ := threshold hB hb E
  refine ⟨E,ε₀,hE,h₀,?_⟩
  intro p ε b U R hp hε hε' hcover hprior
  obtain ⟨hs,hp',he⟩ := hsmall ε hε hε'
  exact close hcover hprior ⟨hp,hi,hB,hh,hl,ha,hd,hε,hs,hp' p (by omega)⟩ hc he

end
end MHDFourCusp.WeakEstimate
