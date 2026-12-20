import FullCuspCurrent
import FullCuspShear
import RightClassical

/-!
# Finite propagation for compactly supported passive clocks

Only the physical datum is constant in each tail. A comparison solution
keeps all the passive variables and replaces the physical state by its
tail value. We choose a speed on a small closed ball around the lifted
constant state. A first-exit argument on each shrinking cell makes this
speed independent of the solution and of the width of the clock cutoff.

The energy argument below localizes `Cartesian.slab_unique` from
`ZerothUniqueness`. We need agreement only on the base of a cone and
a state bound only inside that cone. The gradient bound can depend on
the size of the comparison box.
-/

namespace Cusp.FullCurrent
open Set Filter SimpleWave StripNorm Chain Weights MeasureTheory Strip Cartesian
open scoped ContDiff Topology InnerProductSpace
noncomputable section

section Cut
open Reg

variable {D : Type*} {κ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {n : ℕ} {lo up : Point n} {k : Fin (n+1)} {e : κ → D} {t : κ}
  {σ : Fin (n+1) → κ} {a b : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D}

/-- Positivity of the gate suffices, even arbitrarily near a moving end. -/
theorem cut_zero_interior (d : Cone lo up e t σ o L k a b) {h : ℝ} {Y : D → ℝ}
    (regular : ∀ z ∈ Icc (d.left h) (d.right h), ContinuousAt Y (o h + L z))
    (positive : ∀ z ∈ Icc (d.left h) (d.right h), 0 ≤ Y (o h + L z))
    (bound : (∫ z, (d.cut 1 * Y) (liftCell lo up o L h z) ∂Cell.cellVolume lo up) ≤ 0) :
    ∀ z ∈ Icc lo up, d.left h k < z k → z k < d.right h k → Y (o h + L z) = 0 := by
  let X := fun z => o h + L z
  let f := (d.cut 1 * Y) ∘ X
  have chart : Continuous X := continuous_const.add L.continuous
  have good (z) (hz : z ∈ Icc lo up) : ContinuousAt (d.cut 1 * Y) (X z) ∧ 0 ≤ f z := by
    by_cases inside : z ∈ Icc (d.left h) (d.right h)
    · exact ⟨(gate_smooth d.π d.ρ a (lo k) (up k) d.ν 1).continuous.continuousAt.mul
        (regular z inside),mul_nonneg (gate_nonneg _ _ _ _ _ _ _ _) (positive z inside)⟩
    · have eq := d.cut_current 1 hz inside Y
      exact ⟨continuousAt_const.congr_of_eventuallyEq eq,eq.eq_of_nhds.ge⟩
  have cont : ContinuousOn f (Icc lo up) :=
    fun z hz => ((good z hz).1.comp (x := z) chart.continuousAt).continuousWithinAt
  have nonneg (z) (hz : z ∈ Icc lo up) : 0 ≤ f z := (good z hz).2
  have zero := cell_zero_of_integral_zero d.cell.widths cont nonneg
    (le_antisymm bound (integral_nonneg fun z => nonneg z.val z.property))
  intro z hz left right
  have step {x : ℝ} (hx : 0 < x) : 0 < coneStep x :=
    div_pos (Localize.flat_zero_pos hx) (coneStep_den _)
  have pos : 0 < d.cut 1 (o h + L z) := by
    rw [d.cut_eval,Nat.cast_one,one_mul,one_mul]
    exact mul_pos (step (sub_pos.mpr left)) (step (sub_pos.mpr right))
  exact (mul_eq_zero.mp (show d.cut 1 (o h + L z) * Y (o h + L z) = 0 from zero z hz)).resolve_left
    pos.ne'

end Cut

section Comparison

variable {n : ℕ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E} {U V : Space n → E}
  {T b : ℝ}

def slice (t : ℝ) (z : Point n) := Axes.origin e none t + spatial n z

@[simp] theorem time_slice (t : ℝ) (z : Point n) : time n (slice t z) = t := by
  simp [slice,Axes.origin,Cartesian.time,e]

@[simp] theorem long_slice (t : ℝ) (z : Point n) : longitudinal n (slice t z) = z 0 := by
  simp [slice,Axes.origin,Cartesian.longitudinal,e]

theorem continuous_slice : Continuous (Function.uncurry (slice (n := n))) :=
  (continuous_fst.smul continuous_const).add ((spatial n).continuous.comp continuous_snd)

set_option maxHeartbeats 4600000 in
/-- The speed depends on the compact set H alone. U is only required
to take values in H on the shrinking region and only until time h. -/
theorem short_comparison (hp : ∀ i, 0 < period i) (sys : Branch.Symmetric A D B Ω)
    (compact : IsCompact H) (safe : H ⊆ Ω) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ (b : ℝ), 0 ≤ b → ∀ U V : Space n → E,
    ClassicalSlab period A D Ω 0 b U → ClassicalSlab period A D H 0 b V →
    let a := 1 + ν*b
    (∀ x, time n x = 0 → |longitudinal n x| ≤ a → U x = V x) →
    ∀ h ∈ Ioc (0 : ℝ) b,
    (∀ t ∈ Ioc (0 : ℝ) h, ∀ z ∈ Icc (lower a) (upper a period),
      |z 0| ≤ a - ν*t → U (slice t z) ∈ H) →
    ∀ z ∈ Icc (lower a) (upper a period),
      |z 0| < a - ν*h → U (slice h z) = V (slice h z) := by
  have hr := zero_lt_one (α := ℝ)
  obtain ⟨dir,C,F,normal,law,S,hW⟩ := slab_system hr period hp sys compact safe
  obtain ⟨ν,hν,speed⟩ := S.speed_exists 0
  refine ⟨ν,hν,?_⟩
  intro b hb U V u v a initial target ht near z₀ hz₀ inside
  have ha : 0 < a := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hν.le hb)
  have pu (i) : Function.Periodic U ((axes hr period hp).period i) := by
    rw [axes_period]; exact u.per i
  have pv (i) : Function.Periodic V ((axes hr period hp).period i) := by
    rw [axes_period]; exact v.per i
  have widths (i) : lower a i < upper a period i := by
    cases i using Fin.cases with
    | zero => exact neg_lt_self ha
    | succ i => exact hp i
  let d : Reg.Cone (lower a) (upper a period) e none dir (Axes.origin e none)
      (spatial n) 0 0 b := {
    cell := ⟨widths,normal,fun τ => by
      simpa only [Axes.origin,one_smul] using (hasDerivAt_id' τ).smul_const (e (n := n) none)⟩
    π := longitudinal n
    ρ := time n
    space := by intro τ z; simp [longitudinal,Axes.origin,e]
    clock := by intro τ z; simp [time,Axes.origin,e]
    pt := by simp [longitudinal,e]
    rt := by simp [time,e]
    ν := ν
    nonneg := hν.le
    times := hb
    wide := by
      change -a + ν*(b-0) < a - ν*(b-0)
      unfold a
      linarith }
  let X := fun t z => Axes.origin e none t + spatial n z
  have clock (t z) : time n (X t z) = t := d.clock t z
  obtain ⟨L,hL,bu⟩ := u.bounded a ha
  obtain ⟨M,_,bv⟩ := v.bounded a ha
  obtain ⟨G,hG,current⟩ := zeroth_current S (max L M) (hL.trans (le_max_left _ _))
  let Y := fun y => B (U y) (U y - V y) (U y - V y)
  let P := fun j y => F j (U y) (U y - V y) (U y - V y)
  have eqn {W : Space n → E} {y : Space n} (h : equation A D W y) :
      directional e none W y + ∑ j, C j (W y) (directional e (dir j) W y) = 0 := by
    rw [law (W y) (fun i => directional e i W y),← add_assoc]
    exact h
  have here (t) (h : t ∈ Ioc 0 target) (z) (hz : z ∈ Icc (d.left t) (d.right t)) :
      U (X t z) ∈ S.W := by
    rw [hW]
    apply near t h z ⟨(d.outer h.1.le).1.trans hz.1,hz.2.trans (d.outer h.1.le).2⟩
    have left : -a + ν*(t-0) ≤ z 0 := hz.1 0
    have right : z 0 ≤ a - ν*(t-0) := hz.2 0
    rw [abs_le]
    constructor <;> linarith
  have lowerBound (t) (h : t ∈ Ioc 0 target) (z) (hz : z ∈ Icc (d.left t) (d.right t)) :
      S.lower * ‖U (X t z) - V (X t z)‖^2 ≤ Y (X t z) :=
    (S.metric _ (here t h z hz) _).1
  have regular (t) (h : t ∈ Ioc 0 target) (z) (hz : z ∈ Icc (d.left t) (d.right t)) :
      ContDiffAt ℝ 1 Y (X t z) ∧ (∀ j, ContDiffAt ℝ 1 (P j) (X t z)) ∧
      |P 0 (X t z)| ≤ d.ν * Y (X t z) ∧
      directional e none Y (X t z) + (∑ j, directional e (dir j) (P j) (X t z)) ≤
        G * Y (X t z) := by
    have h' : t ∈ Ioc 0 b := ⟨h.1,h.2.trans ht.2⟩
    have h'' : time n (X t z) ∈ Ioc 0 b := by rwa [clock]
    have cell : z ∈ Icc (lower a) (upper a period) :=
      ⟨(d.outer h.1.le).1.trans hz.1,hz.2.trans (d.outer h.1.le).2⟩
    obtain ⟨hu,eu⟩ := u.pde _ h''
    obtain ⟨hv,ev⟩ := v.pde _ h''
    have first := here t h z hz
    have second : V (X t z) ∈ S.W := by rw [hW]; exact v.states _ (Ioc_subset_Icc_self h'')
    have gu (j) : ‖directional e (dir j) U (X t z)‖ ≤ max L M := by
      rw [directional,← normal j,spatial_single]
      exact (bu t h' z cell j).trans (le_max_left _ _)
    have gv (j) : ‖directional e (dir j) V (X t z)‖ ≤ max L M := by
      rw [directional,← normal j,spatial_single]
      exact (bv t h' z cell j).trans (le_max_right _ _)
    obtain ⟨smooth,flux,ineq⟩ := current U V _ hu hv first second (eqn eu) (eqn ev) gu gv
    exact ⟨smooth,flux,speed _ first _,ineq⟩
  have pos (t) (h : t ∈ Ioc 0 target) (z) (hz : z ∈ Icc (d.left t) (d.right t)) :
      0 ≤ Y (X t z) :=
    (mul_nonneg S.pos.le (sq_nonneg _)).trans (lowerBound t h z hz)
  have same (i) (hi : i ≠ (axes hr period hp).k) :
      upper a period i - lower a i = upper 1 period i - lower 1 i := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => rfl
  have pair := Reg.transverse_of_period (axes hr period hp) (lower a) (upper a period)
    0 b same pu pv
  let Z := Reg.liftCell (lower a) (upper a period) (Axes.origin e none) (spatial n)
  have faces (t) (h : t ∈ Ioc 0 target) (j) (hj : j ≠ 0) (z w)
      (hw : cellPair (lower a) (upper a period) j z w) :
      P j (Z t z) = P j (Z t w) := by
    obtain ⟨p,q⟩ := pair t ⟨h.1.le,h.2.trans ht.2⟩ j hj z w hw
    have eu : U (Z t w) = U (Z t z) := by
      simpa only [add_sub_cancel] using (show U (Z t z + (Z t w - Z t z)) = _ from p (Z t z))
    have ev : V (Z t w) = V (Z t z) := by
      simpa only [add_sub_cancel] using (show V (Z t z + (Z t w - Z t z)) = _ from q (Z t z))
    simp only [P,eu,ev]
  have cont : ContinuousOn (fun p : ℝ × Icc (lower a) (upper a period) => Y (Z p.1 p.2))
      (Icc 0 target ×ˢ univ) := by
    have maps : MapsTo (Function.uncurry Z) (Icc 0 target ×ˢ univ)
        {y | time n y ∈ Icc 0 b} := by
      intro p hp'
      change time n (X p.1 p.2.val) ∈ Icc 0 b
      rw [clock]; exact ⟨hp'.1.1,hp'.1.2.trans ht.2⟩
    have Ycont : ContinuousOn Y {y | time n y ∈ Icc 0 b} := by
      have Bcont : ContinuousOn (B ∘ U) {y | time n y ∈ Icc 0 b} :=
        (show ContinuousOn B Ω from fun z hz =>
          (sys.metric z hz).continuousAt.continuousWithinAt).comp u.cont u.states
      exact (Bcont.clm_apply (u.cont.sub v.cont)).clm_apply (u.cont.sub v.cont)
    exact Ycont.comp d.cell.chart.continuousOn maps
  have estimate := d.continuous_growth (Y := Y) (P := P) ht hG regular pos faces cont 1
  have zero (z : Icc (lower a) (upper a period)) :
      (d.cut 1 * Y) (Z 0 z) = 0 := by
    have h : U (Z 0 z) = V (Z 0 z) := initial _ (clock 0 z.val) (by
      change |longitudinal n (slice 0 z.val)| ≤ a
      rw [long_slice, abs_le]
      exact ⟨z.property.1 0,z.property.2 0⟩)
    simp only [Pi.mul_apply,Y,h,sub_self,map_zero,ContinuousLinearMap.zero_apply,mul_zero]
  have bound : (∫ z, (d.cut 1 * Y) (Z target z)
      ∂Cell.cellVolume (lower a) (upper a period)) ≤ 0 := by
    refine estimate.trans_eq ?_
    change Real.exp _ * (∫ z, (d.cut 1 * Y) (Z 0 z) ∂Cell.cellVolume (lower a) (upper a period)) = 0
    simp only [zero,integral_zero,mul_zero]
  have last : target ∈ Ioc (0 : ℝ) target := ⟨ht.1, le_rfl⟩
  have left : d.left target 0 < z₀ 0 := by
    change -a + ν*(target-0) < z₀ 0
    linarith only [(abs_lt.mp inside).1]
  have right : z₀ 0 < d.right target 0 := by
    change z₀ 0 < a - ν*(target-0)
    simpa only [sub_zero] using (abs_lt.mp inside).2
  have vanishes := cut_zero_interior d (Y := Y) (h := target)
    (fun w hw => (regular _ last w hw).1.continuousAt) (pos _ last) bound z₀ hz₀ left right
  have active : z₀ ∈ Icc (d.left target) (d.right target) := by
    constructor
    · intro i
      by_cases hi : i = 0
      · subst i; exact left.le
      · simpa only [Reg.Cone.left, if_neg hi] using hz₀.1 i
    · intro i
      by_cases hi : i = 0
      · subst i; exact right.le
      · simpa only [Reg.Cone.right, if_neg hi] using hz₀.2 i
  by_contra ne
  have nz : U (X target z₀) - V (X target z₀) ≠ 0 := sub_ne_zero.mpr ne
  exact not_le_of_gt (mul_pos S.pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz)))
    ((lowerBound _ last _ active).trans_eq vanishes)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A first bad point cannot lie on a lateral face either. Its vertical
past is strictly inside the shrinking cone, where the comparison gives
equality. Continuity at the point then contradicts the exit condition. -/
private theorem no_exit {ν a r : ℝ} (hν : 0 < ν) {c : E} {Z : Set (Point n)}
    (kZ : IsCompact Z) (U V : ℝ × Point n → E)
    (u : ContinuousOn U (Icc 0 b ×ˢ Z)) (v : ContinuousOn V (Icc 0 b ×ˢ Z))
    (small : ∀ p ∈ Icc 0 b ×ˢ Z, ‖V p - c‖ < r)
    (same : ∀ z ∈ Z, |z 0| ≤ a → U (0,z) = V (0,z))
    (step : ∀ h ∈ Ioc (0 : ℝ) b,
      (∀ t ∈ Ioc (0 : ℝ) h, ∀ z ∈ Z, |z 0| ≤ a - ν*t → ‖U (t,z) - c‖ ≤ r) →
      ∀ z ∈ Z, |z 0| < a - ν*h → U (h,z) = V (h,z)) :
    ∀ t ∈ Icc (0 : ℝ) b, ∀ z ∈ Z, |z 0| ≤ a - ν*t → ‖U (t,z) - c‖ < r := by
  let K := Icc (0 : ℝ) b ×ˢ Z
  let C := {p : ℝ × Point n | p ∈ K ∧ |p.2 0| ≤ a - ν*p.1}
  let bad := {p | p ∈ C ∧ r ≤ ‖U p - c‖}
  have kK : IsCompact K := isCompact_Icc.prod kZ
  have cl : IsClosed C := kK.isClosed.isClosed_le
    (((continuous_apply 0).comp continuous_snd).abs.continuousOn)
    ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn)
  have closedBad : IsClosed bad :=
    cl.isClosed_le continuousOn_const ((u.mono (fun _ h => h.1)).sub continuousOn_const).norm
  have kbad : IsCompact bad := kK.of_isClosed_subset closedBad (fun _ h => h.1.1)
  intro t ht z hz az
  by_contra! exit
  obtain ⟨p,hp,first⟩ := kbad.exists_isMinOn ⟨(t,z),⟨⟨ht,hz⟩,az⟩,exit⟩
    continuous_fst.continuousOn
  have here : p ∈ K := hp.1.1
  have ne : U p ≠ V p := by
    intro eq
    exact (not_lt_of_ge hp.2) (eq.symm ▸ small p here)
  have pos : 0 < p.1 := by
    apply here.1.1.lt_of_ne
    intro eq
    apply ne
    have h := hp.1.2
    rw [← eq,mul_zero,sub_zero] at h
    simpa only [eq] using same p.2 here.2 h
  have path : Tendsto (fun τ => (τ,p.2)) (𝓝[<] p.1) (𝓝[K] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuousAt_id.prodMk_nhds continuousAt_const).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT pos] with τ hτ
    exact ⟨⟨hτ.1.le,hτ.2.le.trans here.1.2⟩,here.2⟩
  apply ne
  apply tendsto_nhds_unique_of_eventuallyEq ((u p here).tendsto.comp path)
    ((v p here).tendsto.comp path)
  filter_upwards [Ioo_mem_nhdsLT pos] with τ hτ
  apply step τ ⟨hτ.1,hτ.2.le.trans here.1.2⟩ _ p.2 here.2
  · exact hp.1.2.trans_lt (sub_lt_sub_left (mul_lt_mul_of_pos_left hτ.2 hν) a)
  · intro t' ht' z' hz' gap
    by_contra! past
    have bad' : (t',z') ∈ bad :=
      ⟨⟨⟨⟨ht'.1.le, ht'.2.trans (hτ.2.le.trans here.1.2)⟩,hz'⟩,gap⟩,past.le⟩
    exact (not_lt_of_ge (first bad')) (ht'.2.trans_lt hτ.2)

set_option maxHeartbeats 1800000 in
theorem centered_comparison (hp : ∀ i, 0 < period i) (sys : Branch.Symmetric A D B Ω)
    {c : E} {r : ℝ} (safe : Metric.closedBall c r ⊆ Ω) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ (b : ℝ), 0 ≤ b → ∀ U V : Space n → E,
    ClassicalSlab period A D Ω 0 b U → ClassicalSlab period A D (Metric.ball c r) 0 b V →
    (∀ x, time n x = 0 → |longitudinal n x| ≤ 1 + ν*b → U x = V x) →
    ∀ x, time n x = b → longitudinal n x = 0 → U x = V x := by
  obtain ⟨ν,hν,compare⟩ := short_comparison hp sys (isCompact_closedBall c r) safe
  refine ⟨ν,hν,?_⟩
  intro b hb U V u v same x hx hx₀
  rcases hb.eq_or_lt with hb | hb
  · exact same x (hx.trans hb.symm) (by simp [← hb,hx₀])
  let a := 1 + ν*b
  have ha : 0 < a := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hν.le hb.le)
  let Z := Icc (lower a) (upper a period)
  let X := Function.uncurry (slice (n := n))
  have maps : MapsTo X (Icc 0 b ×ˢ Z) {y | time n y ∈ Icc 0 b} := by
    intro p hp'
    change time n (slice p.1 p.2) ∈ Icc 0 b
    rw [time_slice]; exact hp'.1
  have check := compare b hb.le U V u (v.enlarge Metric.ball_subset_closedBall) same
  have keep : ∀ t ∈ Icc (0 : ℝ) b, ∀ z ∈ Z, |z 0| ≤ a - ν*t →
      ‖U (slice t z) - c‖ < r := by
    apply no_exit hν (Z := Z) isCompact_Icc (U ∘ X) (V ∘ X)
      (u.cont.comp continuous_slice.continuousOn maps) (v.cont.comp continuous_slice.continuousOn maps)
    · intro p h
      rw [← dist_eq_norm]
      exact v.states _ (maps h)
    · intro z _ hz
      exact same (slice 0 z) (time_slice _ _) (by rwa [long_slice])
    · intro t ht prev z hz gap
      refine check t ht ?_ z hz gap
      intro t' ht' z' hz' edge
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact prev t' ht' z' hz' edge
  have pu (i) : Function.Periodic U ((axes one_pos period hp).period i) := by
    rw [axes_period]; exact u.per i
  have pv (i) : Function.Periodic V ((axes one_pos period hp).period i) := by
    rw [axes_period]; exact v.per i
  obtain ⟨z,hz,trans,eu,ev⟩ := spatial_pair one_pos hp pu pv x
  have hz₀ : z 0 = 0 := hz.trans hx₀
  have inCell : z ∈ Z := by
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact hz₀.symm ▸ neg_nonpos.mpr ha.le
      | succ i => exact (trans i).1
    · intro i
      cases i using Fin.cases with
      | zero => exact hz₀.symm ▸ ha.le
      | succ i => exact (trans i).2
  rw [eu,ev,hx]
  refine check b ⟨hb,le_rfl⟩ ?_ z inCell ?_
  · intro t ht w hw gap
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (keep t (Ioc_subset_Icc_self ht) w hw gap).le
  · simp [hz₀]


/-- Translation of a right-regular solution in the longitudinal coordinate. -/
def translate (p : ℝ) (x : Space n) := x + p • e (some 0)

@[simp] theorem time_translate (p : ℝ) (x : Space n) :
    time n (translate p x) = time n x := by simp [translate, time, e]

@[simp] theorem long_translate (p : ℝ) (x : Space n) :
    longitudinal n (translate p x) = longitudinal n x + p := by
  simp [translate,longitudinal,e]

omit [FiniteDimensional ℝ E] in
theorem translate_right (p : ℝ) (reg : RightRegular A D T U) :
    RightRegular A D T (U ∘ translate p) := by
  let Q := {x | time n x ∈ Ico 0 T}
  obtain ⟨J,cont,jet⟩ := reg
  have maps : MapsTo (translate p) Q Q := by
    intro x hx
    change time n (translate p x) ∈ Ico 0 T
    rw [time_translate]
    exact hx
  have hc : Continuous (translate (n := n) p) := continuous_id.add continuous_const
  refine ⟨J ∘ translate p,cont.comp hc.continuousOn maps,fun x hx => ?_⟩
  have h := jet _ (maps hx)
  have dh : HasFDerivAt (translate p) (ContinuousLinearMap.id ℝ (Space n)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).add_const _
  exact ⟨h.1.comp x dh.hasFDerivWithinAt maps, h.2⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem translate_periodic (p : ℝ) {v : Space n} (per : Function.Periodic U v) :
    Function.Periodic (U ∘ translate p) v := by
  intro x
  simp only [Function.comp_apply, translate, add_right_comm x v, per _]

omit [FiniteDimensional ℝ E] in
/-- The slab needs local derivative bounds but no compact bound for
the full range of U. The proof uses its continuous right jet on the box. -/
theorem right_slab (reg : RightRegular A D T U)
    (per : ∀ i, Function.Periodic U (period i • e (some i.succ)))
    (hb : b ∈ Ico 0 T) (stay : ∀ x, time n x ∈ Icc 0 b → U x ∈ H) :
    ClassicalSlab period A D H 0 b U := by
  have smooth := reg.contDiff
  obtain ⟨J,cont,jet⟩ := reg
  let W := {x | time n x ∈ Ico 0 T}
  have near (x) (h : time n x ∈ Ioo 0 T) : W ∈ 𝓝 x :=
    ((time n).continuous.tendsto x).eventually
      (mem_of_superset (Ioo_mem_nhds h.1 h.2) Ioo_subset_Ico_self)
  have deriv (x) (h : time n x ∈ Ioo 0 T) : fderiv ℝ U x = J x :=
    ((jet x (Ioo_subset_Ico_self h)).1.hasFDerivAt (near x h)).fderiv
  have inside {x : Space n} (h : time n x ∈ Ioc 0 b) : time n x ∈ Ioo 0 T :=
    ⟨h.1,h.2.trans_lt hb.2⟩
  refine ⟨per,stay,smooth.continuousOn.mono ?_,?_,?_⟩
  · exact fun _ h => ⟨h.1,h.2.trans_lt hb.2⟩
  · intro x hx
    have h := inside hx
    refine ⟨smooth.contDiffAt (near x h),?_⟩
    unfold equation
    rw [deriv x h]
    exact (jet x (Ioo_subset_Ico_self h)).2
  intro a _
  let K := Icc (0 : ℝ) b ×ˢ Icc (lower a) (upper a period)
  let X := fun p : ℝ × Point n => Axes.origin e none p.1 + spatial n p.2
  have hX : Continuous X :=
    (continuous_fst.smul continuous_const).add ((spatial n).continuous.comp continuous_snd)
  have clock (p) : time n (X p) = p.1 := by simp [X,Axes.origin,time,e]
  have maps : MapsTo X K W := by
    intro p hp
    change time n (X p) ∈ Ico 0 T
    rw [clock]
    exact ⟨hp.1.1,hp.1.2.trans_lt hb.2⟩
  have ck : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have columns (j : Fin (n+1)) : ContinuousOn (fun p => J (X p) (e (some j))) K :=
    (cont.comp hX.continuousOn maps).clm_apply continuousOn_const
  choose L bound using fun j => ck.exists_bound_of_continuousOn (columns j)
  obtain ⟨C,hC⟩ := (finite_range L).exists_le
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t ht z hz j
  have hx : time n (X (t,z)) ∈ Ioc 0 b := by rw [clock]; exact ht
  change ‖fderiv ℝ U (X (t,z)) (e (some j))‖ ≤ _
  rw [deriv _ (inside hx)]
  exact (bound j (t,z) ⟨Ioc_subset_Icc_self ht,hz⟩).trans
    ((hC _ (mem_range_self j)).trans (le_max_left _ _))

/-- A single speed works for all centers and all solutions, provided
the comparison field stays in the chosen open ball. -/
theorem local_propagation (hp : ∀ i, 0 < period i) (sys : Branch.Symmetric A D B Ω)
    {c : E} {r : ℝ} (safe : Metric.closedBall c r ⊆ Ω) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ {T : ℝ} {U V : Space n → E},
      RightRegular A D T U → RightRegular A D T V →
      (∀ i, Function.Periodic U (period i • e (some i.succ))) →
      (∀ i, Function.Periodic V (period i • e (some i.succ))) →
      (∀ x, time n x ∈ Ico 0 T → U x ∈ Ω) →
      (∀ x, time n x ∈ Ico 0 T → V x ∈ Metric.ball c r) →
      ∀ x, time n x ∈ Ico 0 T →
      (∀ w, time n w = 0 → |longitudinal n w - longitudinal n x| ≤ 1 + ν*time n x →
        U w = V w) → U x = V x := by
  obtain ⟨ν,hν,run⟩ := centered_comparison hp sys safe
  refine ⟨ν,hν,?_⟩
  intro T U V regU regV perU perV inU inV x hx initial
  let p := longitudinal n x
  have inside (y) (ht : time n y ∈ Icc 0 (time n x)) : time n (translate p y) ∈ Ico 0 T := by
    rw [time_translate]
    exact ⟨ht.1,ht.2.trans_lt hx.2⟩
  have u := right_slab (translate_right p regU) (fun i => translate_periodic p (perU i))
    hx (fun y h => inU _ (inside y h))
  have v := right_slab (translate_right p regV) (fun i => translate_periodic p (perV i))
    hx (fun y h => inV _ (inside y h))
  let w := x - p • e (some 0)
  have eq : translate p w = x := sub_add_cancel _ _
  have timeEq : time n w = time n x := (time_translate p w).symm.trans (congrArg _ eq)
  have location : longitudinal n w = 0 := by
    have same := (long_translate p w).symm.trans (congrArg (longitudinal n) eq)
    exact add_right_cancel (same.trans (zero_add p).symm)
  have base (z) (ht : time n z = 0) (hz : |longitudinal n z| ≤ 1 + ν*time n x) :
      U (translate p z) = V (translate p z) := by
    apply initial _ ((time_translate p z).trans ht)
    rw [long_translate,show longitudinal n x = p from rfl,add_sub_cancel_right]
    exact hz
  have id := run _ hx.1 _ _ u v base w timeEq location
  simpa only [Function.comp_apply,eq] using id

end Comparison

section Auxiliary

open FullShear

variable {n : ℕ} {period : Fin n → ℝ}
  {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E}
  {d : W →L[ℝ] ℝ} {s : W →L[ℝ] (Fin n → ℝ)} {P : W →L[ℝ] W}
  {U : Space n → Aug.State E W} {T : ℝ}

/-- Replacing the physical component by a constant preserves the
augmented PDE, since the passive equation is autonomous. -/
theorem replace_right (u : E)
    (reg : RightRegular (Aug.longitudinal A D d s P) (Aug.transverse D d s) T U) :
    RightRegular (Aug.longitudinal A D d s P) (Aug.transverse D d s) T
      (fun x => Aug.pair u (Aug.passive (U x))) := by
  let L : Aug.State E W →L[ℝ] Aug.State E W := Aug.extra.comp Aug.passive
  obtain ⟨J,cJ,jet⟩ := reg
  refine ⟨fun x => L.comp (J x), continuousOn_const.clm_comp cJ, fun x hx => ?_⟩
  obtain ⟨hJ,pde⟩ := jet x hx
  constructor
  · simp only [Aug.pair_add]
    exact ((L.hasFDerivAt.comp_hasFDerivWithinAt x hJ).const_add _)
  · have eq := congrArg (Aug.passive (E := E) (W := W)) pde
    simp [Aug.longitudinal, Aug.transverse] at eq
    apply (Aug.state_zero_iff _).mpr
    simp [L, Aug.longitudinal, Aug.transverse, eq]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- The constants are chosen before the clock, its longitudinal cutoff,
the time interval and the solution. No bound on the physical range other
than membership in the open augmented domain enters this statement. -/
theorem fixedTail (sys : Branch.Symmetric A D B Ω)
    (d : W →L[ℝ] ℝ) (s : W →L[ℝ] (Fin n → ℝ)) (P : W →L[ℝ] W)
    (hP : ∀ z v, ⟪P z, v⟫_ℝ = ⟪z, P v⟫_ℝ)
    (hp : ∀ i, 0 < period i) {u : E} (hu : u ∈ Ω) :
    ∃ ρ ν : ℝ, 0 < ρ ∧ 0 < ν ∧ ∀ {T : ℝ} {U : Space n → Aug.State E W},
      RightRegular (Aug.longitudinal A D d s P) (Aug.transverse D d s) T U →
      (∀ i, Function.Periodic U (period i • e (some i.succ))) →
      (∀ x, time n x ∈ Ico 0 T → U x ∈ Aug.domain D B Ω d s) →
      (∀ x, time n x ∈ Ico 0 T → ‖Aug.passive (U x)‖ ≤ ρ) →
      ∀ x, time n x ∈ Ico 0 T →
      (∀ w, time n w = 0 → |longitudinal n w - longitudinal n x| ≤ 1 + ν*time n x →
        Aug.physical (U w) = u) → Aug.physical (U x) = u := by
  have system := Aug.symmetric sys d s P hP
  let c : Aug.State E W := Aug.lift u
  have hc : c ∈ Aug.domain D B Ω d s := Aug.lift_mem sys d s hu
  obtain ⟨r,hr,safe⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (system.domain.mem_nhds hc)
  have cont : Continuous (Aug.pair u (W := W)) := by
    have eq : Aug.pair u (W := W) = fun w => Aug.lift u + Aug.extra w := funext (Aug.pair_add u)
    rw [eq]
    exact continuous_const.add Aug.extra.continuous
  have close : Aug.pair u (W := W) 0 ∈ Metric.ball c r := by
    simp [Aug.pair_add, c, hr]
  obtain ⟨ρ,hρ,small⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (cont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds close))
  obtain ⟨ν,hν,compare⟩ := local_propagation hp system safe
  refine ⟨ρ,ν,hρ,hν,?_⟩
  intro T U reg per stay bound x hx initial
  let V := fun z => Aug.pair u (Aug.passive (U z))
  have pv (i) : Function.Periodic V (period i • e (some i.succ)) := by
    intro z
    unfold V
    rw [per i z]
  have inside (z) (ht : time n z ∈ Ico 0 T) : V z ∈ Metric.ball c r := by
    apply small (a := Aug.passive (U z))
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bound z ht
  have same : U x = V x :=
    compare reg (replace_right u reg) per pv stay inside x hx
      (fun z ht hz => Aug.state_ext (initial z ht hz) rfl)
  exact congrArg Aug.physical same

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- Upgrade almost-everywhere equality of the physical trace in the
two tails. A strict inequality at the cutoff suffices for comparison. -/
theorem tail_trace {f : ℝ → E} {R : ℝ} (hf : Continuous f)
    (reg : RightRegular (Aug.longitudinal A D d s P) (Aug.transverse D d s) T U)
    (hT : 0 < T)
    (trace : ∀ᵐ z ∂volume, R < |z 0| → Aug.physical (U (spatial n z)) = f (z 0)) :
    ∀ x, time n x = 0 → R < |longitudinal n x| → Aug.physical (U x) = f (longitudinal n x) := by
  let O : Set (Point n) := {z | R < |z 0|}
  have op : IsOpen O := isOpen_lt continuous_const (continuous_apply 0).abs
  have cont : Continuous (U ∘ spatial n) :=
    reg.contDiff.continuousOn.comp_continuous (spatial n).continuous (fun z => by
      change time n (spatial n z) ∈ Ico 0 T
      simpa [time] using hT)
  have eq : EqOn (Aug.physical ∘ (U ∘ spatial n)) (fun z => f (z 0)) O :=
    Measure.eqOn_of_ae_eq (μ := volume) ((ae_restrict_iff' op.measurableSet).mpr trace)
      (Aug.physical.continuous.comp cont).continuousOn
      (hf.comp (continuous_apply 0)).continuousOn (by rw [op.interior_eq]; exact subset_closure)
  intro x hx hr
  have p : spatial n (spaceProj n x) = x := by
    funext j
    cases j with
    | none => exact hx.symm
    | some _ => rfl
  have h := eq (show spaceProj n x ∈ O from hr)
  simpa only [Function.comp_apply,p] using h

set_option maxHeartbeats 1200000 in
/-- Fix the radius on which the clock must have its prescribed form.
Outside this radius the projected physical field is locally constant
relative to the lifespan, including at time zero. -/
theorem tail_radius (sys : Branch.Symmetric A D B Ω)
    {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} (prof : Branch.Profile A f w x₀ Ω)
    (d : W →L[ℝ] ℝ) (s : W →L[ℝ] (Fin n → ℝ)) (P : W →L[ℝ] W)
    (hP : ∀ z v, ⟪P z, v⟫_ℝ = ⟪z, P v⟫_ℝ)
    (hp : ∀ i, 0 < period i) (R Tmax : ℝ) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ {T : ℝ} {U : Space n → Aug.State E W},
      T ≤ Tmax →
      RightRegular (Aug.longitudinal A D d s P) (Aug.transverse D d s) T U →
      (∀ i, Function.Periodic U (period i • e (some i.succ))) →
      (∀ x, time n x ∈ Ico 0 T → U x ∈ Aug.domain D B Ω d s) →
      (∀ x, time n x = 0 → R < |longitudinal n x| →
        Aug.physical (U x) = f (longitudinal n x)) →
      (∀ x, time n x ∈ Ico 0 T → ‖Aug.passive (U x)‖ ≤ ρ) →
      ∀ x, time n x ∈ Ico 0 T → L < |longitudinal n x| →
        ∃ u, (Aug.physical ∘ U) =ᶠ[𝓝[{z | time n z ∈ Ico 0 T}] x] fun _ => u := by
  obtain ⟨r,tail⟩ := prof.stationary
  obtain ⟨ρp,νp,hρp,hνp,plus⟩ := fixedTail sys d s P hP hp (prof.range r)
  obtain ⟨ρm,νm,hρm,hνm,minus⟩ := fixedTail sys d s P hP hp (prof.range (-r))
  let ν := max νp νm
  have hν : 0 < ν := hνp.trans_le (le_max_left _ _)
  let L := |R| + |r| + 2 + ν*|Tmax|
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min ρp ρm,L,lt_min hρp hρm,hL,?_⟩
  intro T U hT reg per stay trace small
  have speed (x) (hx : time n x ∈ Ico 0 T) (v : ℝ) (hv : v ≤ ν) :
      v * time n x ≤ ν * |Tmax| :=
    mul_le_mul hv (hx.2.le.trans (hT.trans (le_abs_self _))) hx.1 hν.le
  have right (x) (hx : time n x ∈ Ico 0 T) (hx' : L < longitudinal n x) :
      Aug.physical (U x) = f r := by
    apply plus reg per stay (fun z h => (small z h).trans (min_le_left _ _)) x hx
    intro z hz near
    have base := (abs_le.mp near).1
    have hs := speed x hx νp (le_max_left _ _)
    unfold L at hx'
    have far : R < |longitudinal n z| := by
      linarith only [base,hs,hx',le_abs_self (longitudinal n z),le_abs_self R,abs_nonneg r]
    rw [trace z hz far]
    exact tail _ _ (.inl ⟨by linarith only [base,hs,hx',abs_nonneg R,le_abs_self r],le_rfl⟩)
  have left (x) (hx : time n x ∈ Ico 0 T) (hx' : longitudinal n x < -L) :
      Aug.physical (U x) = f (-r) := by
    apply minus reg per stay (fun z h => (small z h).trans (min_le_right _ _)) x hx
    intro z hz near
    have base := (abs_le.mp near).2
    have hs := speed x hx νm (le_max_right _ _)
    unfold L at hx'
    have far : R < |longitudinal n z| := by
      linarith only [base,hs,hx',neg_le_abs (longitudinal n z),le_abs_self R,abs_nonneg r]
    rw [trace z hz far]
    exact tail _ _ (.inr ⟨by linarith only [base,hs,hx',abs_nonneg R,le_abs_self r],le_rfl⟩)
  intro x _ far
  rcases lt_abs.mp far with pos | neg
  · refine ⟨f r,?_⟩
    have nb := ((longitudinal n).continuous.tendsto x).eventually (lt_mem_nhds pos)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds nb] with z hz gap
    exact right z hz gap
  · refine ⟨f (-r),?_⟩
    have h : longitudinal n x < -L := by linarith
    have nb := ((longitudinal n).continuous.tendsto x).eventually (gt_mem_nhds h)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds nb] with z hz gap
    exact left z hz gap

end Auxiliary

section Graph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {U V : Space 2 → E} {d : Plane → ℝ} {T : ℝ}

/-- Domain of a physical solution after undoing the change of clock. -/
def graphRegion (d : Plane → ℝ) (T : ℝ) : Set (Space 2) :=
  {x | time 2 x ∈ Ico 0 (lapse d x * T)}

/-- As in Cartesian.RightRegular, the field of derivatives is taken
relative to the forward domain. We make no assumption at negative times. -/
def GraphRegular (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (d : Plane → ℝ) (T : ℝ) (U : Space 2 → E) : Prop :=
  let Q := graphRegion d T
  ∃ J : Space 2 → Space 2 →L[ℝ] E, ContinuousOn J Q ∧
    ∀ x ∈ Q, HasFDerivWithinAt U (J x) Q x ∧
      J x (e none) + A (U x) (J x (e (some 0))) +
        (∑ j, D j (U x) (J x (e (some j.succ)))) = 0

theorem GraphRegular.contDiff (reg : GraphRegular A D d T U) :
    ContDiffOn ℝ 1 U (graphRegion d T) := by
  obtain ⟨J,cont,jet⟩ := reg
  rw [← zero_add (1 : WithTop ℕ∞),contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro x hx
  exact ⟨_,by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,by simp,
    J,fun y hy => (jet y hy).1,contDiffOn_zero.mpr cont⟩

theorem graphRegion_mem {x : Space 2} (hd : Continuous d)
    (hx : x ∈ graphRegion d T) (h : 0 < time 2 x) : graphRegion d T ∈ 𝓝 x := by
  have c : Continuous (lapse d) := continuous_const.add (hd.comp transverse.continuous)
  have nb := (isOpen_lt (time 2).continuous (c.mul (continuous_const (y := T)))).mem_nhds hx.2
  filter_upwards [nb,((time 2).continuous.tendsto x).eventually (lt_mem_nhds h)] with z hz hz'
  exact ⟨hz'.le,hz⟩

theorem GraphRegular.pde (reg : GraphRegular A D d T U) (hd : Continuous d)
    (x : Space 2) (hx : x ∈ graphRegion d T) (h : 0 < time 2 x) :
    equation A D U x := by
  obtain ⟨_,_,jet⟩ := reg
  unfold equation
  rw [((jet x hx).1.hasFDerivAt (graphRegion_mem hd hx h)).fderiv]
  exact (jet x hx).2

theorem GraphRegular.restrict (reg : GraphRegular A D d T U) {S : ℝ}
    (below : ∀ y, S ≤ (1+d y)*T) : RightRegular A D S U := by
  obtain ⟨J,cont,jet⟩ := reg
  have sub : {x | time 2 x ∈ Ico 0 S} ⊆ graphRegion d T :=
    fun x hx => ⟨hx.1,hx.2.trans_le (below _)⟩
  exact ⟨J,cont.mono sub,fun x hx => ⟨(jet x (sub hx)).1.mono sub,(jet x (sub hx)).2⟩⟩

/-- The tilted row is evaluated on a supplied derivative, including
the right derivative at time zero. -/
def tiltedRow (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (d : Plane → ℝ) (x : Space 2) (u : E) (J : Space 2 →L[ℝ] E) : Prop :=
  (J (e none) - ∑ i, slope d x i • D i u (J (e none))) +
    lapse d x • (A u (J (e (some 0))) + ∑ i, D i u (J (e (some i.succ)))) = 0

def TiltedRegular (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (d : Plane → ℝ) (T : ℝ) (V : Space 2 → E) : Prop :=
  let Q := {x | time 2 x ∈ Ico 0 T}
  ∃ J : Space 2 → Space 2 →L[ℝ] E, ContinuousOn J Q ∧
    ∀ x ∈ Q, HasFDerivWithinAt V (J x) Q x ∧ tiltedRow A D d x (V x) (J x)

theorem row_physical {x : Space 2} {u : E} {J : Space 2 →L[ℝ] E}
    (hd : ContDiffAt ℝ 1 d (transverse x)) (h : lapse d x ≠ 0)
    (row : tiltedRow A D d (toTilt d x) u J) :
    let K := J.comp (fderiv ℝ (toTilt d) x)
    K (e none) + A u (K (e (some 0))) + ∑ i, D i u (K (e (some i.succ))) = 0 := by
  intro K
  have inv : J = K.comp (jacobian d (toTilt d x)) := by
    have hJ : DifferentiableAt ℝ J (toTilt d x) := J.differentiableAt
    have eq := push_deriv hd h hJ
    rw [fderiv_comp _ hJ ((tilt_contDiffAt hd h).differentiableAt le_rfl),
      J.hasFDerivAt.fderiv] at eq
    exact eq
  let z := toTilt d x
  have ht : J (e none) = lapse d z • K (e none) := by
    rw [inv,ContinuousLinearMap.comp_apply,jacobian_time,map_smul]
  have hx : J (e (some 0)) = K (e (some 0)) := by
    rw [inv,ContinuousLinearMap.comp_apply,jacobian_longitudinal]
  have hy (i : Fin 2) : J (e (some i.succ)) =
      K (e (some i.succ)) + slope d z i • K (e none) := by
    rw [inv,ContinuousLinearMap.comp_apply,jacobian_transverse,map_add,map_smul]
  have nonzero : lapse d z ≠ 0 := by rwa [show z = _ from rfl,lapse_tilt]
  apply (smul_eq_zero.mp (show lapse d z •
    (K (e none) + A u (K (e (some 0))) + ∑ i, D i u (K (e (some i.succ)))) = 0 from ?_)).resolve_left
    nonzero
  change tiltedRow A D d z u J at row
  unfold tiltedRow at row
  refine Eq.trans ?_ row
  simp only [ht,hx,hy,map_add,map_smul,smul_add,Finset.sum_add_distrib,Finset.smul_sum]
  conv_rhs =>
    arg 1
    arg 2
    enter [2, i]
    rw [smul_comm]
  abel

theorem TiltedRegular.push (reg : TiltedRegular A D d T V)
    (hd : ContDiff ℝ 1 d) (pos : ∀ y, 0 < 1 + d y) :
    GraphRegular A D d T (V ∘ toTilt d) := by
  obtain ⟨J,cont,jet⟩ := reg
  have maps : MapsTo (toTilt d) (graphRegion d T) {x | time 2 x ∈ Ico 0 T} :=
    fun x hx => (time_tilt_mem (show 0 < lapse d x from pos _)).mpr hx
  have smooth : ContDiff ℝ 1 (toTilt d) :=
    contDiff_iff_contDiffAt.mpr fun x => tilt_contDiffAt hd.contDiffAt (pos _).ne'
  have derivative : Continuous (fderiv ℝ (toTilt d)) :=
    (smooth.fderiv_right (m := 0) (by simp)).continuous
  refine ⟨fun x => (J (toTilt d x)).comp (fderiv ℝ (toTilt d) x),
    (cont.comp smooth.continuous.continuousOn maps).clm_comp derivative.continuousOn,?_⟩
  intro x hx
  obtain ⟨hJ,row⟩ := jet _ (maps hx)
  exact ⟨hJ.comp x ((smooth.differentiable le_rfl x).hasFDerivAt.hasFDerivWithinAt) maps,
    row_physical hd.contDiffAt (pos _).ne' row⟩

/-- This is the only uniqueness of a relative derivative needed at the
initial slice. There is always a positive time direction inside the slab. -/
theorem forward_unique {x : Space 2} (hx : time 2 x ∈ Ico 0 T) :
    UniqueDiffWithinAt ℝ {z | time 2 z ∈ Ico 0 T} x := by
  have pos := hx.1.trans_lt hx.2
  have cv : Convex ℝ {z | time 2 z ∈ Ico 0 T} :=
    (convex_Ico (0 : ℝ) T).linear_preimage (time 2).toLinearMap
  apply uniqueDiffOn_convex cv _ x hx
  obtain ⟨t,ht,hT⟩ := exists_between pos
  refine ⟨t • e none,mem_interior_iff_mem_nhds.mpr ?_⟩
  have here : time 2 (t • e none) ∈ Ioo 0 T := by simp [ht,hT]
  exact ((time 2).continuous.tendsto _).eventually
    (mem_of_superset (isOpen_Ioo.mem_nhds here) Ioo_subset_Ico_self)

end Graph

section Projection
open FullShear

variable {period : Fin 2 → ℝ} {E W : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E}
  {d : W →L[ℝ] ℝ} {s : W →L[ℝ] Plane} {P : W →L[ℝ] W}
  {U : Space 2 → Aug.State E W} {T L : ℝ} {q : Plane → ℝ}

/-- The clock need only be correct on the central strip. Where the
physical field is locally constant all terms of the physical row vanish,
regardless of the values of the passive variables. -/
theorem physical_tilted
    (reg : RightRegular (Aug.longitudinal A D d s P) (Aug.transverse D d s) T U)
    (stay : ∀ x, time 2 x ∈ Ico 0 T → U x ∈ Aug.domain D B Ω d s)
    (core : ∀ x, time 2 x ∈ Ico 0 T → |longitudinal 2 x| ≤ L →
      d (Aug.passive (U x)) = q (transverse x) ∧ s (Aug.passive (U x)) = slope q x)
    (far : ∀ x, time 2 x ∈ Ico 0 T → L < |longitudinal 2 x| →
      ∃ u, (Aug.physical ∘ U) =ᶠ[𝓝[{z | time 2 z ∈ Ico 0 T}] x] fun _ => u) :
    TiltedRegular A D q T (Aug.physical ∘ U) := by
  let Q := {z | time 2 z ∈ Ico 0 T}
  obtain ⟨J,cJ,jet⟩ := reg
  refine ⟨fun x => Aug.physical.comp (J x),continuousOn_const.clm_comp cJ,?_⟩
  intro x hx
  obtain ⟨diff,row⟩ := jet x hx
  have hJ := Aug.physical.hasFDerivAt.comp_hasFDerivWithinAt x diff
  refine ⟨hJ,?_⟩
  rcases le_or_gt |longitudinal 2 x| L with here | away
  · obtain ⟨hd,hs⟩ := core x hx here
    have id := ((Aug.row_iff (stay x hx) A P (J x (e none)) (J x (e (some 0)))
      (fun i => J x (e (some i.succ)))).mp row).1
    rw [Aug.clock, Aug.timeMatrix_apply, Aug.scale, hd, hs] at id
    exact id
  · obtain ⟨u,eq⟩ := far x hx away
    have const : HasFDerivWithinAt (𝕜 := ℝ) (Aug.physical ∘ U) 0 Q x :=
      (hasFDerivWithinAt_const (𝕜 := ℝ) u x Q).congr_of_eventuallyEq eq (eq.eq_of_nhdsWithin hx)
    have zero := (forward_unique hx).eq hJ const
    change tiltedRow A D q x (Aug.physical (U x)) (Aug.physical.comp (J x))
    rw [zero]
    simp [tiltedRow]

variable [FiniteDimensional ℝ W]

/-- Projection from the augmented problem all the way to a solution
of the original PDE on the graph. The radius L is fixed before choosing
the passive profile, its cutoff, the tilted lifespan and the solution. -/
theorem project_solution (sys : Branch.Symmetric A D B Ω)
    {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} (prof : Branch.Profile A f w x₀ Ω)
    (d : W →L[ℝ] ℝ) (s : W →L[ℝ] Plane) (P : W →L[ℝ] W)
    (hP : ∀ z v, ⟪P z, v⟫_ℝ = ⟪z, P v⟫_ℝ)
    (hp : ∀ i, 0 < period i) (R Tmax : ℝ) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ {T : ℝ} {U : Space 2 → Aug.State E W},
      T ≤ Tmax →
      RightRegular (Aug.longitudinal A D d s P) (Aug.transverse D d s) T U →
      (∀ i, Function.Periodic U (period i • e (some i.succ))) →
      (∀ x, time 2 x ∈ Ico 0 T → U x ∈ Aug.domain D B Ω d s) →
      (∀ x, time 2 x = 0 → R < |longitudinal 2 x| →
        Aug.physical (U x) = f (longitudinal 2 x)) →
      (∀ x, time 2 x ∈ Ico 0 T → ‖Aug.passive (U x)‖ ≤ ρ) →
      ∀ q : Plane → ℝ, ContDiff ℝ 1 q → (∀ y, 0 < 1 + q y) →
      (∀ i, Function.Periodic q (period i • (Pi.single i 1 : Plane))) →
      (∀ x, time 2 x ∈ Ico 0 T → |longitudinal 2 x| ≤ L →
        d (Aug.passive (U x)) = q (transverse x) ∧ s (Aug.passive (U x)) = slope q x) →
      let V := (Aug.physical ∘ U) ∘ toTilt q
      GraphRegular A D q T V ∧
      (∀ x, time 2 x = 0 → V x = Aug.physical (U x)) ∧
      (∀ i, Function.Periodic V (period i • e (some i.succ))) ∧
      (∀ x ∈ graphRegion q T, V x ∈ Ω) := by
  obtain ⟨ρ,L,hρ,hL,compare⟩ := tail_radius sys prof d s P hP hp R Tmax
  refine ⟨ρ,L,hρ,hL,?_⟩
  intro T U ht reg per stay trace small q hq pos periodic core V
  have far := compare ht reg per stay trace small
  have tilted := physical_tilted reg stay core far
  refine ⟨tilted.push hq pos,?_,?_,?_⟩
  · intro x hx
    simp only [V,Function.comp_apply,tilt_initial q hx]
  · intro i
    apply push_periodic (periodic i)
    intro x
    exact congrArg Aug.physical (per i x)
  · intro x hx
    exact (stay _ ((time_tilt_mem (show 0 < lapse q x from pos _)).mpr hx)).1

end Projection
end
end Cusp.FullCurrent
#print axioms Cusp.FullCurrent.fixedTail
#print axioms Cusp.FullCurrent.tail_radius
#print axioms Cusp.FullCurrent.tail_trace
#print axioms Cusp.FullCurrent.TiltedRegular.push
#print axioms Cusp.FullCurrent.project_solution
#print axioms Cusp.FullCurrent.GraphRegular.pde
#print axioms Cusp.FullCurrent.GraphRegular.restrict
