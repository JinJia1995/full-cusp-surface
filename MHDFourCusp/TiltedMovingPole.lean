import MHDFourCusp.TiltedChartFour
import MHDFourCusp.TiltedChartBend
import MHDFourCusp.TiltedChartJetBound
import MHDFourCusp.TiltedChartSourceGerm
import MHDFourCusp.CuspTube
import FiberMinimum

/-!
# The minimizing pressure label and the physical gradient pole

At an arbitrary contact label of an actual open trial, the pressure
spacing has a unique minimizer on every sufficiently late transverse
fibre. Evaluate the full physical differential on this moving label.
Its residue is the same as on the ray at the fixed terminal label.
The proof uses neither a derivative of the minimizer nor an extension
of the pressure chart through the first zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart db D)
open Divergence (dt)
open Sobolev (pole poleMatrix graphSpeed)
open MaterialShrink (normalUnits normalUnits_upper)
open scoped ContDiff

variable {a b : Strip.Point 2} {P : Problem 2 State} {u : Development P}
  {q q₀ : Chart} {t₀ ε T B k r c C : ℝ} {i : Family} {g : Icc a b → ℝ} {w : Budget}
  {F : Point → Point} {G X A : Icc a b → ℝ} {R : Icc a b → State} {Z v : Icc a b → Q}

/-- Replacing only the longitudinal coordinate, also at a period seam. -/
def normalLabel (y : Icc a b) (x : ℝ) : Strip.Point 2 :=
  Fin.cases x (fun j : Fin 2 => y.val j.succ)

@[simp] theorem normalLabel_self (y : Icc a b) : normalLabel y (y.val 0) = y.val := by
  funext j
  cases j using Fin.cases <;> simp [normalLabel]

@[simp] theorem normalLabel_zero (y : Icc a b) (x : ℝ) : normalLabel y x 0 = x := by
  simp [normalLabel]

@[simp] theorem normalLabel_succ (y : Icc a b) (x : ℝ) (j : Fin 2) :
    normalLabel y x j.succ = y.val j.succ := by simp [normalLabel]

theorem normalLabel_mem (y : Icc a b) {x : ℝ} (hx : x ∈ Icc (a 0) (b 0)) :
    normalLabel y x ∈ Icc a b := by
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => simpa using hx.1
    | succ j => simpa using y.property.1 j.succ
  · intro j
    cases j using Fin.cases with
    | zero => simpa using hx.2
    | succ j => simpa using y.property.2 j.succ

private def closedLabel (y : Icc a b) (x : ℝ) : Icc a b :=
  if h : x ∈ Icc (a 0) (b 0) then ⟨_,normalLabel_mem y h⟩ else y

private theorem closedLabel_eq (y : Icc a b) {x : ℝ} (hx : x ∈ Icc (a 0) (b 0)) :
    (closedLabel y x).val = normalLabel y x := by simp [closedLabel,hx]

private theorem at_normal_deriv (s : ℝ) (y : Icc a b) (x : ℝ) :
    HasDerivAt (fun z => atLabel s (normalLabel y z)) db x := by
  have line : (fun z => atLabel s (normalLabel y z)) =
      fun z : ℝ => atLabel s (normalLabel y 0) + z • db := by
    funext z
    have shift : normalLabel y z =
        normalLabel y 0 + z • (Pi.single 0 1 : Strip.Point 2) := by
      funext j
      cases j using Fin.cases <;> simp [Pi.single_apply]
    rw [shift,atLabel,map_add,map_smul,Cartesian.spatial_single,← add_assoc]
    rfl
  rw [line]
  simpa only [one_smul] using
    ((hasDerivAt_id' x).smul_const db).const_add (atLabel s (normalLabel y 0))

/-- Spacing as a function of one unscaled label. -/
def normalSpacing (q : Chart) (F : Point → Point) (y : Icc a b) (s x : ℝ) :=
  q.J (F (atLabel s (normalLabel y x)))

def normalPosition (q : Chart) (F : Point → Point) (y : Icc a b) (s x : ℝ) :=
  q.Φ (F (atLabel s (normalLabel y x)))

theorem Trial.normalPosition_deriv (d : Trial u q₀ t₀ i ε g w)
    (y : Icc a b) {s x : ℝ} (hs : s ∈ Ico 0 d.T) (hx : x ∈ Icc (a 0) (b 0)) :
    HasDerivAt (normalPosition d.q d.F y s) (normalSpacing d.q d.F y s x) x := by
  obtain ⟨hd,_,hf,_⟩ := d.data s hs ⟨_,normalLabel_mem y hx⟩
  have p := (PressureRows.HasD.eval (hd.graph.differentiableAt (by simp)) db).comp hf
  change HasDerivAt ((d.q.Φ ∘ d.F) ∘ (fun z => atLabel s (normalLabel y z)))
    (d.q.J (d.F (atLabel s (normalLabel y x)))) x
  rw [show d.q.J (d.F (atLabel s (normalLabel y x))) = _ from p.value.symm]
  exact p.diff.hasFDerivAt.comp_hasDerivAt x (at_normal_deriv s y x)

private theorem tube_center {J : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 < T)
    (slices : ∀ s ∈ Ico 0 T, Tube.Slice (J s) r c C (ε*(T-s)) t) :
    ∃ m : ℝ → ℝ, (∀ s ∈ Ico 0 T, Tube.Minimizes (J s) r (m s)) ∧
      Tendsto m (𝓝[<] T) (𝓝 t) ∧ ∀ᶠ s in 𝓝[<] T, |m s| ≤ r/2 := by
  classical
  let m : ℝ → ℝ := fun s => if h : s ∈ Ico 0 T then (slices s h).minimum.choose else t
  have hm (s) (hs : s ∈ Ico 0 T) : Tube.Minimizes (J s) r (m s) := by
    simp only [m,dif_pos hs]
    exact (slices s hs).minimum.choose_spec
  have hT : Tendsto (fun s => C/c * (ε*(T-s))) (𝓝[<] T) (𝓝 0) := by
    simpa using ((show Tendsto (fun s => s) (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds).const_sub T
      |>.const_mul ε |>.const_mul (C/c))
  have hr := (slices 0 ⟨le_rfl,ht⟩).radius
  refine ⟨m,hm,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro δ hδ
    filter_upwards [Ico_mem_nhdsLT ht,hT.eventually (gt_mem_nhds (pow_pos hδ 2))] with s hs h
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (((slices s hs).shift (hm s hs)).trans_lt h) hδ.le
  · filter_upwards [Ico_mem_nhdsLT ht,hT.eventually (gt_mem_nhds
      (show 0 < (r/4)^2 by positivity))] with s hs h
    exact (slices s hs).middle (hm s hs) h.le

private theorem Differential.ratio_at_min (h : Differential u q F T G i ε B Z v)
    (ht : 0 < T) (cv : Continuous v) (nn : ∀ z, 0 ≤ G z)
    {y : Icc a b} (zero : G y = 0) {z : ℝ → Icc a b}
    (lim : Tendsto z (𝓝[<] T) (𝓝 y))
    (minimizes : ∀ s ∈ Ico 0 T,
      q.J (F (atLabel s (z s))) ≤ q.J (F (atLabel s y))) :
    Tendsto (fun s => q.J (F (atLabel s (z s))) / (T-s)) (𝓝[<] T) (𝓝 (-(v y).2.1.1)) := by
  have h₀ : Tendsto (fun s => B*(T-s)) (𝓝[<] T) (𝓝 0) := by
    simpa using ((show Tendsto (fun s => s) (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds).const_sub T
      |>.const_mul B)
  have vel : Tendsto (fun s => -(v (z s)).2.1.1) (𝓝[<] T) (𝓝 (-(v y).2.1.1)) :=
    ((cv.tendsto y).comp lim).snd_nhds.fst_nhds.fst_nhds.neg
  have low := vel.sub h₀
  have high := h₀.const_add (-(v y).2.1.1)
  rw [sub_zero] at low
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [Ico_mem_nhdsLT ht] with s hs
    rw [le_div_iff₀ (sub_pos.mpr hs.2)]
    linarith only [nn (z s),(abs_le.mp (h.remainder s hs (z s))).1]
  · filter_upwards [Ico_mem_nhdsLT ht] with s hs
    have top := (abs_le.mp (h.remainder s hs y)).2
    rw [zero] at top
    rw [div_le_iff₀ (sub_pos.mpr hs.2)]
    linarith only [top,minimizes s hs]

/-- No regularity of the comparison path is needed. The regular terms in
all four columns vanish after multiplication by the same time factor. -/
private theorem DomainTrace.moving_pole (h : DomainTrace u q F T G X Z R A)
    (dif : Differential u q F T G i ε B Z v)
    (ht : 0 < T) (he : 0 < ε) (cv : Continuous v) (nn : ∀ z, 0 ≤ G z)
    (sm : ∀ s ∈ Ico 0 T, ∀ y : Icc a b, Smooth q (F (atLabel s y)))
    {y : Icc a b} (zero : G y = 0) (spec : (symbols q.e).RegularAt (Z y))
    {z : ℝ → Icc a b} (lim : Tendsto z (𝓝[<] T) (𝓝 y))
    (minimizes : ∀ s ∈ Ico 0 T,
      q.J (F (atLabel s (z s))) ≤ q.J (F (atLabel s y))) :
    Tendsto (fun s => (T-s) • jacobian u q F (z s) s)
      (𝓝[<] T) (𝓝 (poleMatrix q (Z y) (v y))) := by
  let p := fun s => F (atLabel s (z s))
  have hs : ∀ᶠ s in 𝓝[<] T, Smooth q (p s) := by
    filter_upwards [Ico_mem_nhdsLT ht] with s h' using sm s h' (z s)
  have hw : Tendsto (fun s => state q (p s)) (𝓝[<] T) (𝓝 (Z y)) :=
    h.packed.tendsto_comp h.continuous.2.1.continuousAt lim
  have hj := (h.spacing y).trans zero
  have hpos := (mul_pos (clockFactor_pos i) he).trans_le (dif.rate y).1
  have hi := (dif.ratio_at_min ht cv nn zero lim minimizes).inv₀ hpos.ne'
  have hb : Tendsto (fun s => (T-s) • D db q.u (q.graph (p s))) (𝓝[<] T)
      (𝓝 (pole q (Z y) (v y))) := by
    apply (hi.smul (residue hs hw spec hj).1).congr'
    filter_upwards [hs] with s h'
    rw [smul_smul,inv_div,div_mul_cancel₀ _ h'.valid.positive.ne']
  have h₀ : Tendsto (fun s => T-s) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto (fun s => s) (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds).const_sub T
  have hg : graphSpeed q (Z y) = q.e.speed ((Z y).1,(Z y).2.1.2) := by
    rw [graphSpeed,hj,zero_mul,sub_zero]
  have mat : Tendsto (fun s => (T-s) • fderiv ℝ q.u (q.graph (p s)))
      (𝓝[<] T) (𝓝 (poleMatrix q (Z y) (v y))) := by
    rw [← Sobolev.poleMatrix_eq]
    simpa only [hg,zero_smul,zero_sub,neg_smul] using scaled_matrix hs hw spec h₀ hb
  refine mat.congr' ?_
  filter_upwards [Ico_mem_nhdsLT ht] with s h'
  exact congrArg ((T-s) • ·) (h.inside s h' (z s)).2.1.fderiv_eq

def tubeLow (i : Family) (k : ℝ) : ℝ := min (clockFactor i) (k/2)
def tubeHigh (i : Family) (w : Budget) : ℝ := max (fastFactor i) ((w.B₀+2)/2)

theorem tubeLow_pos (i : Family) (hk : 0 < k) : 0 < tubeLow i k :=
  lt_min (clockFactor_pos i) (half_pos hk)

theorem tubeHigh_pos (i : Family) (w : Budget) : 0 < tubeHigh i w :=
  (fastFactor_pos i).trans_le (le_max_left _ _)

/-- The quadratic tube estimate is uniform in the trial, the contact and
the time. The constants depend on the entrance costs and the family. -/
theorem Budget.normal_slices (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w)
      {r c C : ℝ} {m : ℝ → ℝ} {G : Icc a b → ℝ},
      0 < r → a 0 = -r → b 0 = r → Source u q₀ t₀ ε c k C a b →
      LastSpacing i ε 0 d.T (fun s (y : Icc a b) => d.q.J (d.F (atLabel s y))) m G →
      ∀ y, G y = 0 →
      (∀ s ∈ Ico 0 d.T, Tube.Slice (normalSpacing d.q d.F y s) r
        (tubeLow i k) (tubeHigh i w) (ε*(d.T-s)) (y.val 0)) ∧
      (∀ᶠ s in 𝓝[<] d.T, ∀ x, Tube.Minimizes (normalSpacing d.q d.F y s) r x →
        |x| ≤ r/2 → ∀ z ∈ Tube.Labels r,
        normalSpacing d.q d.F y s x + k/2*(z-x)^2 ≤ normalSpacing d.q d.F y s z) := by
  have small : ∀ᶠ ε : ℝ in 𝓝 0, fastFactor i*(51/49)*ε^47 < w.d*(w.Δ/4)^2 :=
    (show ContinuousAt (fun x : ℝ => fastFactor i*(51/49)*x^47) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using mul_pos w.hd (pow_pos (div_pos w.hΔ (by norm_num)) 2))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds,w.late_bend i hk,
    w.jet_bound i] with ε he fee bend bound
  intro P u q₀ t₀ a b g d r c C m G hr left right src last y zero
  have h₀ : |y.val 0| ≤ r/4 := by
    have endpt := last.zero_label d.pos he.1 zero (d.floor y)
    have quad : w.d*(y.val 0)^2 ≤ w.d*(w.Δ*ε^2/4)^2 := by
      linarith only [endpt,mul_lt_mul_of_pos_right fee (pow_pos he.1 4)]
    have slope := d.right
    rw [right] at slope
    apply le_trans _ (div_le_div_of_nonneg_right slope (by norm_num : (0:ℝ) ≤ 4))
    have := w.hΔ
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    exact le_of_mul_le_mul_left quad w.hd
  have h₁ : |y.val 0| < r := h₀.trans_lt (by linarith only [hr])
  have member (x : ℝ) (hx : x ∈ Icc (-r) r) : x ∈ Icc (a 0) (b 0) := by rwa [left,right]
  have at_y : closedLabel y (y.val 0) = y := by
    apply Subtype.ext
    rw [closedLabel_eq y (member _ (abs_le.mp h₁.le)),normalLabel_self]
  have late := bend d fun z => by
    rw [d.source_bend z (src.smooth z) (src.field z)]
    exact src.curve z
  let f := normalSpacing d.q d.F y
  let j := d.q.J ∘ d.F
  let g₁ := fun s x => step (some 0) j (atLabel s (normalLabel y x))
  let g₂ := fun s x => step (some 0) (step (some 0) j) (atLabel s (normalLabel y x))
  let J := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
  have jets : ∀ᶠ s in 𝓝[<] d.T, ∀ x ∈ Icc (-r) r,
      HasDerivAt (f s) (g₁ s x) x ∧ HasDerivAt (g₁ s) (g₂ s x) x ∧
      k ≤ g₂ s x ∧ g₂ s x ≤ w.B₀+2 := by
    filter_upwards [Ico_mem_nhdsLT d.pos,late] with s hs hl
    intro x hx
    let z : Icc a b := ⟨_,normalLabel_mem y (member x hx)⟩
    have reg := d.spacing_smooth s hs z
    have hd := at_normal_deriv s y x
    have df := (reg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun z => atLabel s (normalLabel y z)) x hd
    have dg := ((step_smooth reg (some 0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun z => atLabel s (normalLabel y z)) x hd
    refine ⟨df,dg,?_,?_⟩
    · exact (hl z).le.trans_eq (jet_linear (d.data s hs z).2.2.2.1.self_of_nhds J
        [some 0,some 0]).symm
    · have top := bound d s hs z [some 0,some 0] (by simp)
      rw [Real.norm_eq_abs] at top
      exact (le_abs_self _).trans top
  have limits (x : ℝ) (hx : x ∈ Icc (-r) r) :
      Tendsto (fun s => f s x) (𝓝[<] d.T) (𝓝 (G (closedLabel y x))) := by
    have h := last.limit.tendsto_at (closedLabel y x)
    simp only [closedLabel_eq y (member x hx)] at h
    exact h
  have quad := SimpleWave.fiber_minimum (F := G ∘ closedLabel y) h₁
    (by simp only [Function.comp_apply,at_y,zero]) (fun x _ => last.nonneg _) limits hk jets
  constructor
  · intro s hs
    refine ⟨hr,tubeLow_pos i hk,tubeHigh_pos i w,(mul_pos he.1 (sub_pos.mpr hs.2)).le,h₀,?_,?_⟩
    · intro x hx
      have sm := d.spacing_smooth s hs ⟨_,normalLabel_mem y (member x hx)⟩
      have h := sm.continuousAt.comp (f := fun z => atLabel s (normalLabel y z))
        (at_normal_deriv s y x).continuousAt
      exact h.continuousWithinAt
    intro x hx
    have time := last.cone s hs (closedLabel y x)
    simp only [closedLabel_eq y (member x hx)] at time
    obtain ⟨l,h⟩ := quad x hx
    simp only [Function.comp_apply] at l h
    unfold normalSpacing
    have ht := (mul_pos he.1 (sub_pos.mpr hs.2)).le
    constructor
    · rw [mul_add]
      refine (add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left (clockFactor i) (k/2)) ht)
        (mul_le_mul_of_nonneg_right (min_le_right (clockFactor i) (k/2)) (sq_nonneg _))).trans ?_
      linarith only [l,time.1]
    · rw [mul_add]
      refine le_trans ?_ (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left (fastFactor i) ((w.B₀+2)/2)) ht)
        (mul_le_mul_of_nonneg_right (le_max_right (fastFactor i) ((w.B₀+2)/2)) (sq_nonneg _)))
      linarith only [h,time.2]
  · filter_upwards [jets] with s js
    intro x hx mid z hz
    have inner : Icc (-r) r ∈ 𝓝 x := Icc_mem_nhds
      (abs_lt.mp (mid.trans_lt (half_lt_self hr))).1 (abs_lt.mp (mid.trans_lt (half_lt_self hr))).2
    have mn : IsMinOn (f s) (Icc (-r) r) x := fun z hz => hx.2 z hz
    have dz := (mn.isLocalMin inner).hasDerivAt_eq_zero (js x hx.1).1
    have t := SimpleWave.fiber_taylor hx.1 hz js
    simpa only [dz,zero_mul,add_zero] using t.1

private theorem Budget.terminal_spectrum (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w)
      {Z : Icc a b → Q},
      TendstoUniformly (fun s (y : Icc a b) => state d.q (d.F (atLabel s y))) Z (𝓝[<] d.T) →
      ∀ y, (symbols d.q.e).RegularAt (Z y) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    packed_last (X := State) w.A w.C (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j)
      w.E w.Δ w.area w.B₀ w.J₀ w.hΔ w.ha w.hB i] with ε he pack
  intro P u q₀ t₀ a b g d Z limit y
  have width : w.Δ*ε^2 ≤ b 0-a 0 := by
    linarith only [d.left,d.right,mul_pos w.hΔ (pow_pos he.1 2)]
  obtain ⟨_,_,trace⟩ := pack a b d.sub d.sides width d.area 0 d.T d.N
    (state d.q ∘ d.F) (fun β => jet β (d.q.Φ ∘ d.F)) d.S d.pos d.order d.low
    (fun s hs y => ⟨(d.data s hs y).1.valid.positive,(d.data s hs y).2.2.2.1⟩)
    (fun y => ⟨d.cap y,d.rate y⟩) d.jets d.paid d.upper
    (fun short => d.restart (by simpa only [zero_add] using short))
  obtain ⟨W,_,lim,_,entry⟩ := trace [] (by simp)
  have eq : Z y = W y := tendsto_nhds_unique (limit.tendsto_at y) (lim.tendsto_at y)
  obtain ⟨_,_,spec,mem⟩ := physical_range he.1.ne' d.reg
  rw [← d.scaled] at spec
  apply spec _ (mem _ (d.balls y ?_))
  rw [Metric.mem_closedBall,dist_eq_norm,← map_sub,eq]
  apply le_of_mul_le_mul_left _ he.1
  refine (normalUnits_upper he.1 he.2.le _).trans ?_
  exact (entry y).trans_eq (by ring)

/-- A uniform conclusion about every single contact of an actual open
trial. The time stamp is in Cartesian time throughout this fibre.
The same limiting state and time jet enter the fixed-ray pole and the
pole at the minimizing label of each slice. -/
theorem Budget.moving (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w)
      {r c C : ℝ},
      0 < r → a 0 = -r → b 0 = r → Source u q₀ t₀ ε c k C a b →
      ∃ (G : Icc a b → ℝ) (m : ℝ → ℝ), ∃ X Z R A v,
        LastSpacing i ε 0 d.T (fun s (y : Icc a b) => d.q.J (d.F (atLabel s y))) m G ∧
        DomainTrace u d.q d.F d.T G X Z R A ∧ Continuous v ∧
        Differential u d.q d.F d.T G i ε (w.B₀+1) Z v ∧
        ∀ y, G y = 0 → (∀ z : Icc a b, (∀ j : Fin 2, z.val j.succ = y.val j.succ) → g z = 1) →
        ∃ M : ℝ → ℝ,
          Tendsto M (𝓝[<] d.T) (𝓝 (y.val 0)) ∧
          (∀ s ∈ Ico 0 d.T, let J := normalSpacing d.q d.F y s
            Tube.Slice J r (tubeLow i k) (tubeHigh i w) (ε*(d.T-s)) (y.val 0) ∧
            Tube.Minimizes J r (M s) ∧
            ∀ x ∈ Tube.Labels r, let z := normalLabel y x
              d.F (atLabel s z) = atLabel (t₀+s) z ∧
              physicalRay d.q d.F z s ∈ u.dom ∧
              HasDerivAt (normalPosition d.q d.F y s) (J x) x) ∧
          (∀ᶠ s in 𝓝[<] d.T, |M s| ≤ r/2 ∧ ∀ x,
            Tube.Minimizes (normalSpacing d.q d.F y s) r x → x = M s) ∧
          Tendsto (fun s => normalSpacing d.q d.F y s (M s)/(d.T-s))
            (𝓝[<] d.T) (𝓝 (-(v y).2.1.1)) ∧
          Tendsto (fun s => normalPosition d.q d.F y s (M s)) (𝓝[<] d.T) (𝓝 (X y)) ∧
          Tendsto (fun s => u.sol (physicalRay d.q d.F (normalLabel y (M s)) s))
            (𝓝[<] d.T) (𝓝 (Z y).1) ∧
          Tendsto (fun s => (t₀+d.T - Cartesian.time 2 (physicalRay d.q d.F (normalLabel y (M s)) s)) •
            jacobian u d.q d.F (normalLabel y (M s)) s) (𝓝[<] d.T) (𝓝 (poleMatrix d.q (Z y) (v y))) := by
  filter_upwards [self_mem_nhdsWithin,w.sheets i,w.terminal_spectrum i,w.normal_slices i hk]
    with ε he sheet spec tube
  change 0 < ε at he
  intro P u q₀ t₀ a b g d r c C hr left right src
  obtain ⟨h,hT,hq,hF,hB⟩ := sheet d
  have last := h.last
  have dyn := h.dynamics
  rw [hT,hq,hF] at last
  rw [hT,hq,hF,hB] at dyn
  obtain ⟨X,Z,R,A,v,trace,cv,dif,_,sm⟩ := dyn
  refine ⟨h.G,h.m,X,Z,R,A,v,last,trace,cv,dif,?_⟩
  intro y zero unit
  obtain ⟨slices,late⟩ := tube d hr left right src last y zero
  obtain ⟨M,small,lim,mid⟩ := tube_center d.pos slices
  let z := fun s => closedLabel y (M s)
  have member (x : ℝ) (hx : x ∈ Tube.Labels r) : x ∈ Icc (a 0) (b 0) := by
    rw [left,right]
    exact hx
  have eq (s) (hs : s ∈ Ico 0 d.T) : (z s).val = normalLabel y (M s) :=
    closedLabel_eq y (member _ (small s hs).1)
  have hz : Tendsto z (𝓝[<] d.T) (𝓝 y) := by
    rw [tendsto_subtype_rng,tendsto_pi_nhds]
    intro j
    cases j using Fin.cases with
    | zero =>
      apply lim.congr'
      filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
      rw [eq s hs,normalLabel_zero]
    | succ j =>
      apply tendsto_const_nhds.congr'
      filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
      rw [eq s hs,normalLabel_succ]
  have compare (s) (hs : s ∈ Ico 0 d.T) :
      d.q.J (d.F (atLabel s (z s))) ≤ d.q.J (d.F (atLabel s y)) := by
    have hmin := (small s hs).2 _ (slices s hs).reference
    unfold normalSpacing at hmin
    rw [normalLabel_self] at hmin
    rw [eq s hs]
    exact hmin
  have stamp (s x : ℝ) (hx : x ∈ Tube.Labels r) :
      d.F (atLabel s (normalLabel y x)) = atLabel (t₀+s) (normalLabel y x) := by
    let l : Icc a b := ⟨_,normalLabel_mem y (member x hx)⟩
    have speed : g l = 1 := unit l fun j => normalLabel_succ y x j
    simpa only [speed,mul_one] using d.clock s l
  refine ⟨M,lim,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    refine ⟨slices s hs,small s hs,?_⟩
    intro x hx
    exact ⟨stamp s x hx,(trace.inside s hs ⟨_,normalLabel_mem y (member x hx)⟩).1,
      d.normalPosition_deriv y hs (member x hx)⟩
  · filter_upwards [late,mid,Ico_mem_nhdsLT d.pos] with s gap close hs
    refine ⟨close,?_⟩
    intro x hx
    have bound := gap _ (small s hs) close x hx.1
    by_contra ne
    have pos := mul_pos (half_pos hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    linarith only [pos,bound,hx.2 _ (small s hs).1]
  · apply (dif.ratio_at_min d.pos cv last.nonneg zero hz compare).congr'
    filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
    rw [eq s hs]
    rfl
  · apply (trace.position.tendsto_comp trace.continuous.1.continuousAt hz).congr'
    filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
    rw [eq s hs]
    rfl
  · apply (trace.packed.tendsto_comp trace.continuous.2.1.continuousAt hz).fst_nhds.congr'
    filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
    rw [← eq s hs]
    exact (trace.inside s hs (z s)).2.2.1.symm
  · apply (trace.moving_pole dif d.pos he cv last.nonneg sm zero (spec d trace.packed y)
      hz compare).congr'
    filter_upwards [Ico_mem_nhdsLT d.pos] with s hs
    have ht : Cartesian.time 2 (physicalRay d.q d.F (normalLabel y (M s)) s) = t₀+s := by
      unfold physicalRay Chart.graph
      rw [stamp s _ (small s hs).1]
      simp [atLabel,Cartesian.time,db,Divergence.dx,dt,Cartesian.e]
    rw [eq s hs,ht,add_sub_add_left_eq_sub]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.normal_slices
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.moving

