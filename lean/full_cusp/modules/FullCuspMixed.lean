import TerminalActualSubsequence
import TerminalGraphActualLimit
import TerminalFiberJets

/-!
# Simultaneous mixed jets on one final time slice

For each smooth approximation choose a single regular prefix ending
within 1/(i+1) of its first time. Every mixed derivative of the difference
from the plane graph is controlled throughout this prefix by the low
envelope in the smooth theorem. Freeze its value at the end of the
prefix. Compactness then applies to the finite family of all words at
once. No derivative of a frozen function in the time direction is used.
-/
namespace Cusp.FullMixed
open Set Filter StripNorm Frame Chain Weights SimpleWave Strip FromGraph
open scoped Topology ContDiff
noncomputable section

section Bounds
variable {ι κ : Type} {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
    {n : ℕ} {lo up : Point n} {R : ℝ} (ax : Axes e t a y θ l lo up R)
    {s T δ : ℝ} {W : D → F} {N : ℕ} {w : List κ}

def Bound (W : D → F) (s T δ : ℝ) (N : ℕ) : Prop :=
  ∀ u ∈ Icc s T, ∀ w : List κ, w.length ≤ N+1 → ∀ z,
    ‖mixed e w W (ax.point u z)‖ ≤ δ

theorem along (e : κ → D) (hW : ContDiff ℝ ∞ W) (w : List κ) (j : κ)
    {L : ℝ → D} {u : ℝ} (h : HasDerivAt L (e j) u) :
    HasDerivAt (fun v => mixed e w W (L v)) (mixed e (j::w) W (L u)) u := by
  have dh := ((contDiff_infty_iff_fderiv.mp (Composition.smooth e w hW)).1
    (L u)).hasFDerivAt.comp_hasDerivAt u h
  change HasDerivAt _ (directional e j (mixed e w W) (L u)) _ at dh
  rw [ValueRate.commute e j w hW,← mixed_cons] at dh
  exact dh

theorem time_bound (hW : ContDiff ℝ ∞ W) (bound : Bound ax W s T δ N)
    (hw : w.length ≤ N) {u v : ℝ} (hu : u ∈ Icc s T) (hv : v ∈ Icc s T)
    (z : Icc lo up) :
    ‖mixed e w W (ax.point v z) - mixed e w W (ax.point u z)‖ ≤ δ*|v-u| := by
  have est (q r : ℝ) (hq : s ≤ q) (hr : r ≤ T) (h : q ≤ r) :
      ‖mixed e w W (ax.point r z)-mixed e w W (ax.point q z)‖ ≤ δ*(r-q) := by
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun τ _ => (along e hW w t (ax.velocity z τ)).hasDerivWithinAt)
      (fun τ hτ => bound τ ⟨hq.trans hτ.1,hτ.2.le.trans hr⟩ (t::w)
        (Nat.succ_le_succ hw) z) r (right_mem_Icc.mpr h)
  rcases le_total u v with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact est u v hu.1 hv.2 h
  · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact est v u hv.1 hu.2 h

theorem space_bound (hW : ContDiff ℝ ∞ W) (bound : Bound ax W s T δ N)
    (hw : w.length ≤ N) {u : ℝ} (hu : u ∈ Icc s T) (z z' : Icc lo up) :
    ‖mixed e w W (ax.point u z') - mixed e w W (ax.point u z)‖ ≤
      (n+1:ℝ)*δ*dist z' z := by
  have h (i : κ) (q : Icc lo up) :
      ‖mixed e (i::List.replicate 0 a) (mixed e w W) (ax.point u q)‖ ≤ δ := by
    change ‖directional e i (mixed e w W) _‖ ≤ δ
    rw [ValueRate.commute e i w hW, ← mixed_cons]
    exact bound u hu (i::w) (Nat.succ_le_succ hw) q
  simpa only [List.replicate_zero,Subtype.dist_eq,dist_eq_norm] using
    ax.labelBox_lipschitz u (Composition.smooth e w hW) 0 h z z'

end Bounds

variable {ι κ : Type} {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
    {n : ℕ} {lo up : Point n} {R : ℝ} {ax : Axes e t a y θ l lo up R}
    {s T δ : ℝ} {N : ℕ} {w : List κ} {W : ℕ → D → F} {p : ℕ → ℝ}

/-- All words use a single sequence and one subsequence. The indexing
list is unrestricted. The estimates and limits are asserted through N. -/
structure Family (ax : Axes e t a y θ l lo up R) (W : ℕ → D → F)
    (p : ℕ → ℝ) (s T δ : ℝ) (N : ℕ) where
  sub : ℕ → ℕ
  mono : StrictMono sub
  jet : List κ → ℝ → Icc lo up → F
  smooth : ∀ i, ContDiff ℝ ∞ (W i)
  start : ∀ i, s ≤ p i
  finish : Tendsto p atTop (𝓝 T)
  bounds : ∀ i, Bound ax (W i) s (p i) δ N
  cont : ∀ w, w.length ≤ N →
    Continuous (fun z : Icc s T × Icc lo up => jet w z.1 z.2)
  limit : ∀ w, w.length ≤ N →
    TendstoUniformly (fun i (z : Icc s T × Icc lo up) =>
      mixed e w (W (sub i)) (ax.point (min z.1.val (p (sub i))) z.2))
      (fun z => jet w z.1 z.2) atTop

theorem extract [Fintype κ] [DecidableEq κ] [ProperSpace F]
    (smooth : ∀ i, ContDiff ℝ ∞ (W i))
    (start : ∀ i, s ≤ p i) (finish : Tendsto p atTop (𝓝 T))
    (bounds : ∀ i, Bound ax (W i) s (p i) δ N) :
    Nonempty (Family ax W p s T δ N) := by
  classical
  let J := ↥(words κ N)
  let A := fun i u (z : Icc lo up) (w : J) => mixed e w.val (W i) (ax.point u z)
  let M : ℝ := 1 + |δ| + (n+1:ℝ)*|δ|
  have hM : 0 < M := by dsimp [M]; positivity
  have h₁ : δ ≤ M := (le_abs_self _).trans (by
    dsimp [M]; linarith only [show 0 ≤ (n+1:ℝ)*|δ| by positivity])
  have h₂ : (n+1:ℝ)*δ ≤ M := by
    dsimp [M]
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self δ)
      (show 0 ≤ (n+1:ℝ) by positivity),abs_nonneg δ]
  have val (i : ℕ) (u : ℝ) (hu : u ∈ Icc s (p i)) (z : Icc lo up) :
      A i u z ∈ Metric.closedBall (0 : J → F) M := by
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hM.le]
    intro w
    exact (bounds i u hu w.val (Nat.le_succ_of_le (mem_words.mp w.prop)) z).trans h₁
  have modulus (ε : ℝ) (hε : 0 < ε) :
      ∃ r > 0, ∀ i t u, t ∈ Icc s (p i) → u ∈ Icc s (p i) →
      ∀ x z, |t-u| < r → dist x z < r → dist (A i t x) (A i u z) < ε := by
    let r := ε/(2*M)
    have hr : 0 < r := div_pos hε (by positivity)
    refine ⟨r,hr,?_⟩
    intro i v u hv hu x z htu hx
    rw [dist_pi_lt_iff hε]
    intro w
    let F := fun v z => mixed e w.val (W i) (ax.point v z)
    have hw : w.val.length ≤ N := mem_words.mp w.prop
    have ht := (time_bound ax (smooth i) (bounds i) hw hu hv x).trans
      (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    have hs := (space_bound ax (smooth i) (bounds i) hw hu z x).trans
      (mul_le_mul_of_nonneg_right h₂ dist_nonneg)
    calc
      dist (F v x) (F u z) ≤ dist (F v x) (F u x) + dist (F u x) (F u z) := dist_triangle _ _ _
      _ ≤ M*|v-u| + M*dist x z := by
        rw [dist_eq_norm (F v x),dist_eq_norm (F u x)]
        exact add_le_add ht hs
      _ < M*r + M*r := add_lt_add (mul_lt_mul_of_pos_left htu hM)
        (mul_lt_mul_of_pos_left hx hM)
      _ = ε := by dsimp [r]; field_simp; ring
  obtain ⟨sub,G,hsub,hG,hlim⟩ := TerminalUpgrade.clamped_uniform_subseq
    (r := T) p A (Metric.closedBall 0 M) (isCompact_closedBall _ _) start val modulus
  let jet := fun (w : List κ) (u : ℝ) (z : Icc lo up) =>
    if hw : w ∈ words κ N then
      if hu : u ∈ Icc s T then G (⟨u,hu⟩,z) ⟨w,hw⟩ else 0
    else 0
  have eq (w : List κ) (hw : w.length ≤ N) (z : Icc s T × Icc lo up) :
      jet w z.1 z.2 = G z ⟨w,mem_words.mpr hw⟩ := by
    dsimp only [jet]
    rw [dif_pos (mem_words.mpr hw),dif_pos z.1.prop]
  refine ⟨⟨sub,hsub,jet,smooth,start,finish,bounds,?_,?_⟩⟩
  · intro w hw
    simp only [eq w hw]
    exact (continuous_apply _).comp hG
  · intro w hw
    rw [Metric.tendstoUniformly_iff] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with i hi z
    rw [eq w hw]
    exact (dist_pi_lt_iff hε).mp (hi z) ⟨w,mem_words.mpr hw⟩

namespace Family
variable (f : Family ax W p s T δ N) {u v : ℝ} {z : Icc lo up}

theorem pointwise (hw : w.length ≤ N) (hu : u ∈ Icc s T) (z : Icc lo up) :
    Tendsto (fun i => mixed e w (W (f.sub i)) (ax.point (min u (p (f.sub i))) z))
      atTop (𝓝 (f.jet w u z)) := (f.limit w hw).tendsto_at (⟨u,hu⟩,z)

theorem regular (hw : w.length ≤ N) (hu : u ∈ Ico s T) (z : Icc lo up) :
    Tendsto (fun i => mixed e w (W (f.sub i)) (ax.point u z))
      atTop (𝓝 (f.jet w u z)) := by
  apply (f.pointwise hw (Ico_subset_Icc_self hu) z).congr'
  filter_upwards [(f.finish.comp f.mono.tendsto_atTop).eventually
    (lt_mem_nhds hu.2)] with i hi
  rw [min_eq_left (show u < p (f.sub i) from hi).le]

theorem bounded (hw : w.length ≤ N) (hu : u ∈ Icc s T) (z : Icc lo up) :
    ‖f.jet w u z‖ ≤ δ := by
  apply le_of_tendsto (f.pointwise hw hu z).norm
  exact Eventually.of_forall fun i =>
    f.bounds _ _ ⟨le_min hu.1 (f.start _),min_le_right _ _⟩ w (Nat.le_succ_of_le hw) z

theorem spatial_lipschitz (hw : w.length ≤ N) (hu : u ∈ Icc s T) (x z : Icc lo up) :
    ‖f.jet w u x - f.jet w u z‖ ≤ (n+1:ℝ)*δ*dist x z := by
  apply le_of_tendsto ((f.pointwise hw hu x).sub (f.pointwise hw hu z)).norm
  exact Eventually.of_forall fun i =>
    space_bound ax (f.smooth _) (f.bounds _) hw
      ⟨le_min hu.1 (f.start _),min_le_right _ _⟩ z x

theorem time_lipschitz (hw : w.length ≤ N) (hu : u ∈ Icc s T) (hv : v ∈ Icc s T)
    (z : Icc lo up) : ‖f.jet w v z - f.jet w u z‖ ≤ δ * |v-u| := by
  have hm {q : ℝ} (h : q ≤ T) :
      Tendsto (fun i => min q (p (f.sub i))) atTop (𝓝 q) := by
    have lim := (tendsto_const_nhds (x := q)).min (f.finish.comp f.mono.tendsto_atTop)
    rwa [min_eq_left h] at lim
  apply le_of_tendsto_of_tendsto ((f.pointwise hw hv z).sub (f.pointwise hw hu z)).norm
    (((hm hv.2).sub (hm hu.2)).abs.const_mul δ)
  exact Eventually.of_forall fun i =>
    time_bound ax (f.smooth _) (f.bounds _) hw
      ⟨le_min hu.1 (f.start _),min_le_right _ _⟩
      ⟨le_min hv.1 (f.start _),min_le_right _ _⟩ z

/-- Use an open time interval that lies strictly inside all sufficiently
late prefixes. On that interval none of the times are frozen. -/
theorem time_derivative (hw : w.length < N) (hu : u ∈ Ioo s T) (z : Icc lo up) :
    HasDerivAt (fun v => f.jet w v z) (f.jet (t::w) u z) u := by
  obtain ⟨v,huv,hv⟩ := exists_between hu.2
  have he : TendstoUniformlyOn (fun i q => mixed e (t::w) (W (f.sub i)) (ax.point q z))
      (fun q => f.jet (t::w) q z) atTop (Ioo s v) := by
    have hlim := Metric.tendstoUniformly_iff.mp (f.limit (t::w) hw)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hlim ε hε,(f.finish.comp f.mono.tendsto_atTop).eventually
      (lt_mem_nhds hv)] with i hi hlate q hq
    have h := hi (⟨q,hq.1.le,(hq.2.trans hv).le⟩,z)
    dsimp only at h
    rw [min_eq_left (hq.2.trans (show v < p (f.sub i) from hlate)).le] at h
    exact h
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo he
    (Eventually.of_forall fun i q _ => along e (f.smooth (f.sub i)) w t (ax.velocity z q))
    (fun q hq => f.regular hw.le ⟨hq.1.le,hq.2.trans hv⟩ z) ⟨hu.1,huv⟩

/-- On a fixed time slice the frozen time is independent of the spatial
point, so this derivative holds at both time endpoints as well. The
curve lifts any one of the spatial axes, including the label axis. -/
theorem spatial_derivative (hw : w.length < N) (hu : u ∈ Icc s T)
    {I : Set ℝ} (hI : IsOpen I) (hv : v ∈ I) (j : κ) (L : ℝ → Icc lo up)
    (hd : ∀ q ∈ I, HasDerivAt (fun r => ax.L (L r).val) (e j) q) :
    HasDerivAt (fun q => f.jet w u (L q)) (f.jet (j::w) u (L v)) v := by
  have he := ((f.limit (j::w) hw).comp
    (fun q => ((⟨u,hu⟩ : Icc s T),L q))).tendstoUniformlyOn (s := I)
  exact hasDerivAt_of_tendstoUniformlyOn hI he
    (Eventually.of_forall fun i q hq => along e (f.smooth (f.sub i)) w j
      ((hd q hq).const_add (Axes.origin e t (min u (p (f.sub i))))))
    (fun q _ => f.pointwise hw.le hu (L q)) hv

end Family

section Smooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    {b : Normal.Symbols ι E} {K : Set (Q ι E)} {φ : D → Q ι E × ℝ}
    {U₀ : E} {c : ℝ}

/-- The prefix is attached to the given physical field. It also has
a point of small spacing, with an upper bound in terms of the distance
from its end to the first singular time. -/
structure Prefix (ax : Axes e t a y θ l lo up R) (b : Normal.Symbols ι E)
    (K : Set (Q ι E)) (U₀ : E) (φ : D → Q ι E × ℝ)
    (s T c δ : ℝ) (N : ℕ) (field : D → E) (v : ℝ) (W : D → Q ι E × ℝ) : Prop where
  inside : v ∈ Ico s T
  smooth : ContDiff ℝ ∞ W
  bounds : Bound ax W s v δ N
  attach : ∀ u ∈ Icc s v, ∀ z, let x := ax.point u z
    let q := (W x + φ x).1
    let X := ax.labelLine u z (W x + φ x).2
    q ∈ K ∧ q = recover a y b (physicalJet e field X) ∧
    c*(T-u) ≤ q.2.1.1 ∧ 0 < q.2.1.1 ∧
    q.2.1.1 = (b.ℓ (directional e a field X))⁻¹ ∧
    b.ℓ (q.1-U₀) = z.val ax.k ∧
    (mixed e [a] W x + mixed e [a] φ x).2 = q.2.1.1
  approach : ∃ z, (W (ax.point v z) + φ (ax.point v z)).1.2.1.1 ≤
    ((1+1/20)*c)*(T-v)
  periodic : CompleteSpace D → ∃ P : D → Q ι E × ℝ, ContDiff ℝ ∞ P ∧
    (∀ i, Function.Periodic P (ax.period i)) ∧
    ∀ u ∈ Icc s v, ∀ z, P =ᶠ[𝓝 (ax.point u z)] (W+φ)

variable [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ E]
    {S : Q ι E → LocalEnergy.Form E} {A : E → E →L[ℝ] E}
    {f : ℝ → E} {w₀ : ℝ → ℝ} {x₀ : ℝ}
    {ref : Reference b f w₀ x₀ K} {axes : Axes e t a y θ l lo up ref.r}
    {win : ShapeWindow ref} {τ ξ ρ : ℝ} {Tᵢ : ℕ → ℝ}
    {field : ℕ → D → E} {order : ℕ}

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ E] in
def background (ref : Reference b f w₀ x₀ K) (θ l : D →L[ℝ] ℝ) :=
  join (planeState ι l θ (f ∘ ref.ξ) ref.ξ (w₀ ∘ ref.ξ))
    (planePosition l θ ref.ξ (w₀ ∘ ref.ξ))

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ E] in
theorem smooth_background (wave : Datum b A f w₀ x₀) :
    ContDiff ℝ ∞ (background ref θ l) :=
  join_smooth (planeState_smooth ι l θ (wave.smooth.comp ref.smooth) ref.smooth
    (wave.speed.comp ref.smooth)) (planePosition_smooth l θ ref.smooth
      (wave.speed.comp ref.smooth))

set_option maxHeartbeats 2200000 in
omit [FiniteDimensional ℝ E] in
theorem smooth_prefix {V : D → E} {v : ℝ}
    (wave : Datum b A f w₀ x₀) (res : SmoothResult axes win S A N V τ T ξ ρ)
    (hs : 0 < Plane.T w₀ x₀-τ) (hv : v ∈ Ico (Plane.T w₀ x₀-τ) T)
    (size : order+1 < 7*sob (n+1)) :
    ∃ W, Prefix axes b K (f x₀) (background ref θ l)
      (Plane.T w₀ x₀-τ) T ref.c (ξ*(ref.c/100)) order V v W := by
  classical
  obtain ⟨roots,_,_,h,g,J,align,_,ok,labels,low,late,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z₀,_,_,_,gap⟩ := res
  let s₀ := Plane.T w₀ x₀-τ
  let B := Plane.T w₀ x₀+τ
  let v' : Ico s₀ (min T B) := ⟨v,hv.1,lt_min hv.2 (hv.2.trans late)⟩
  let G := g v'
  let P := join G.q G.φ
  letI := axes.nonempty
  let φ := background ref θ l
  let W := P-φ
  have cp : ContDiff ℝ ∞ P := join_smooth (G.initial z₀).graph (G.initial z₀).position
  have cf : ContDiff ℝ ∞ φ := smooth_background wave
  have cw := cp.sub cf
  have eq (x : D) : W x + φ x = P x := sub_add_cancel _ _
  have map (u) (hu : u ∈ Icc s₀ v) (z : Icc lo up) :
      (P (axes.point u z)).1.2.1.1 = J u z := congrFun (low v' u hu).1 z
  refine ⟨W,hv,cw,?_,?_,?_,?_⟩
  · intro u hu j hj z
    have small : envelope (n+1) e W axes.point u ≤ ξ*(ref.c/100) := (low v' u hu).2.2
    exact (envelope_le (n+1) e cw axes.continuous).mp small j (hj.trans_lt size) z
  · intro u hu z
    let x := axes.point u z
    let X := axes.labelLine u z (G.φ x)
    have here : u ∈ Ico s₀ T := ⟨hu.1,hu.2.trans_lt hv.2⟩
    have hx : θ X = u := (axes.labelLine_coord u z (G.φ x)).1
    have phys : G.U =ᶠ[𝓝 X] V := by
      unfold G
      rw [(ok v').physical,(align v').1]
      exact prefixField_germ θ (e t) s₀ (min T B) V v' hs (hx.symm ▸ hu)
    have sm : ContDiff ℝ ∞ G.U := (ok v').physical.symm ▸ (h v').bracket.smooth
    have he : u ∈ Icc s₀ G.stop := ⟨hu.1,hu.2.trans (ok v').stop.ge⟩
    have atP := G.eqn u he z
    have recov := (atP.chart.entry_recover atP.position sm).eq_of_nhds
    have hjet : physicalJet e G.U X = physicalJet e V X :=
      Prod.ext phys.eq_of_nhds (funext fun j => (Germ.mixed_eventuallyEq e [j] phys).eq_of_nhds)
    have rec' : G.q x = recover a y b (physicalJet e V X) :=
      recov.trans (congrArg (recover a y b) hjet)
    have hbd : BddBelow (range (J u)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨q,rfl⟩
      rw [← map u hu]
      exact (G.eqn u he q).positive.le
    have floor : ref.c*(T-u) ≤ J u z :=
      (gap u here).1.trans (csInf_le hbd (mem_range_self z))
    have hj := (map u hu z).trans (labels v' u hu z).2
    dsimp only
    simp only [show background ref θ l = φ from rfl,eq]
    refine ⟨?_,rec',floor.trans_eq (map u hu z).symm,atP.positive,hj,
      atP.chart.label.self_of_nhds.trans (axes.at_point u z).2,?_⟩
    · change G.q x ∈ K
      rw [rec']
      have pos : 0 < branchSlope e a l b V x (G.φ x) :=
        inv_pos.mp (atP.positive.trans_eq hj)
      exact interior_subset (roots v' u hu z _ (labels v' u hu z).1 pos)
    · change (mixed e [a] (P-φ) x + mixed e [a] φ x).2 = _
      rw [mixed_sub e _ cp cf,Pi.sub_apply,sub_add_cancel]
      unfold P
      rw [join_mixed e _ (G.initial z).graph (G.initial z).position]
      exact atP.chart.phi_a.eq_of_nhds
  · refine ⟨z₀,?_⟩
    change (W _ + φ _).1.2.1.1 ≤ _
    rw [eq,map v ⟨hv.1,le_rfl⟩]
    exact (gap v hv).2.2
  · intro hD
    letI : CompleteSpace D := hD
    let h₀ := h v'
    let π := fun z : ℝ × Icc lo up => (θ (axes.point z.1 z.2),l (axes.point z.1 z.2))
    have cp' : Continuous π :=
      (θ.continuous.comp axes.continuous).prodMk (l.continuous.comp axes.continuous)
    have compact : IsCompact (Icc s₀ v ×ˢ (univ : Set (Icc lo up))) :=
      isCompact_Icc.prod isCompact_univ
    have sub : π '' (Icc s₀ v ×ˢ (univ : Set (Icc lo up))) ⊆ h₀.B := by
      rintro _ ⟨⟨u,z⟩,hu,rfl⟩
      exact h₀.contains u hu.1 z
    obtain ⟨Φ,cΦ,per,root⟩ := h₀.bracket.select (compact.image cp') sub
    refine ⟨join G.q Φ,join_smooth (G.initial z₀).graph cΦ,
      fun i x => Prod.ext (G.periodic i x) (per i x),?_⟩
    intro u hu z
    have hP := G.eqn u ⟨hu.1,hu.2.trans (ok v').stop.ge⟩ z
    let x := axes.point u z
    have roots' := root x (mem_image_of_mem π (show (u,z) ∈ Icc s₀ v ×ˢ univ from
      ⟨hu,mem_univ _⟩))
    have inner : G.φ x ∈ Ioo (h₀.lo x) (h₀.hi x) := ((ok v').inverse u hu z).1.1
    have pull : (fun z => (G.q z).1) =ᶠ[𝓝 x] h₀.u ∘ graphMap e a l G.φ := by
      have h' := hP.chart.physical.pull
      rw [show h₀.u = G.U from (ok v').physical.symm]
      exact h'
    have cφ := hP.position.continuous.continuousAt (x := x)
    change join G.q Φ =ᶠ[𝓝 x] (W+φ)
    filter_upwards [roots',pull,hP.chart.label,
      h₀.bracket.left.continuousAt.eventually_lt cφ inner.1,
      cφ.eventually_lt h₀.bracket.right.continuousAt inner.2] with X hX hx hl h₁ h₂
    have rootAt : branchLabel e a l b (f x₀) h₀.u X (G.φ X) = l X :=
      (congrArg (fun q => b.ℓ (q - f x₀)) hx.symm).trans hl
    rw [Pi.add_apply,eq]
    exact Prod.ext rfl ((hX.2.2 _ ⟨h₁.le,h₂.le⟩ rootAt).symm)

/-- One prefix per smooth approximation suffices for a common limit.
The endpoints are chosen from the actual lifespans. -/
structure MixedGraph (ax : Axes e t a y θ l lo up R) (b : Normal.Symbols ι E)
    (K : Set (Q ι E)) (U₀ : E) (φ : D → Q ι E × ℝ) (field : ℕ → D → E)
    (Tᵢ : ℕ → ℝ) (s T c δ : ℝ) (order : ℕ) where
  p : ℕ → ℝ
  W : ℕ → D → Q ι E × ℝ
  horizon : Tendsto Tᵢ atTop (𝓝 T)
  order_pos : 1 ≤ order
  openTime : s < T
  positive : 0 < c
  reference : ContDiff ℝ ∞ φ
  prefixes : ∀ i, Prefix ax b K U₀ φ s (Tᵢ i) c δ order (field i) (p i) (W i)
  family : Family ax W p s T δ order

theorem smooth_approximation_mixed_jets
    (wave : Datum b A f w₀ x₀)
    (res : ∀ i, SmoothResult axes win S A N (field i) τ (Tᵢ i) ξ ρ)
    (hs : 0 < Plane.T w₀ x₀-τ) (ht : ∀ i, Plane.T w₀ x₀-τ < Tᵢ i)
    (hT : Tendsto Tᵢ atTop (𝓝 T)) (hTs : Plane.T w₀ x₀-τ < T)
    (ord : 1 ≤ order) (size : order+1 < 7*sob (n+1)) :
    Nonempty (MixedGraph axes b K (f x₀) (background ref θ l) field Tᵢ
      (Plane.T w₀ x₀-τ) T ref.c (ξ*(ref.c/100)) order) := by
  let s₀ := Plane.T w₀ x₀-τ
  let p := fun i : ℕ => max s₀ (Tᵢ i-1/(i+1:ℝ))
  have valid (i : ℕ) : p i ∈ Ico s₀ (Tᵢ i) :=
    ⟨le_max_left _ _,max_lt (ht i) (sub_lt_self _ (by positivity))⟩
  have final : Tendsto p atTop (𝓝 T) := by
    have h := (tendsto_const_nhds (x := s₀)).max
      (hT.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    rwa [sub_zero,max_eq_right hTs.le] at h
  choose W hW using fun i => smooth_prefix wave (res i) hs (valid i) size
  letI := FiniteDimensional.proper ℝ E
  obtain ⟨F⟩ := extract (fun i => (hW i).smooth) (fun i => (valid i).1) final
    (fun i => (hW i).bounds)
  exact ⟨⟨p,W,hT,ord,hTs,ref.positive,smooth_background wave,hW,F⟩⟩

end Smooth

namespace MixedGraph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {b : Normal.Symbols ι E} {K : Set (Q ι E)} {φ : D → Q ι E × ℝ}
    {U₀ : E} {c : ℝ} {Tᵢ : ℕ → ℝ} {field : ℕ → D → E}
    (g : MixedGraph ax b K U₀ φ field Tᵢ s T c δ N) {u v : ℝ}

def jet (w : List κ) (u : ℝ) (z : Icc lo up) :=
  g.family.jet w u z + mixed e w φ (ax.point u z)

theorem close (hw : w.length ≤ N) (hu : u ∈ Icc s T) (z : Icc lo up) :
    ‖g.jet w u z - mixed e w φ (ax.point u z)‖ ≤ δ := by
  rw [jet,add_sub_cancel_right]
  exact g.family.bounded hw hu z

theorem continuous (hw : w.length ≤ N) :
    Continuous (fun z : Icc s T × Icc lo up => g.jet w z.1 z.2) :=
  (g.family.cont w hw).add ((Composition.smooth e w g.reference).continuous.comp
    (ax.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))

theorem time_derivative (hw : w.length < N) (hu : u ∈ Ioo s T) (z : Icc lo up) :
    HasDerivAt (fun r => g.jet w r z) (g.jet (t::w) u z) u :=
  (g.family.time_derivative hw hu z).add (along e g.reference w t (ax.velocity z u))

theorem spatial_derivative (hw : w.length < N) (hu : u ∈ Icc s T)
    {I : Set ℝ} (hI : IsOpen I) (hv : v ∈ I) (j : κ) (L : ℝ → Icc lo up)
    (hd : ∀ q ∈ I, HasDerivAt (fun r => ax.L (L r).val) (e j) q) :
    HasDerivAt (fun q => g.jet w u (L q)) (g.jet (j::w) u (L v)) v :=
  (g.family.spatial_derivative hw hu hI hv j L hd).add
    (along e g.reference w j ((hd v hv).const_add (Axes.origin e t u)))

theorem time_lipschitz (hw : w.length ≤ N)
    (hu : u ∈ Icc s T) (hv : v ∈ Icc s T) (z : Icc lo up)
    {B : ℝ} (bound : ∀ q ∈ Icc s T, ‖mixed e (t::w) φ (ax.point q z)‖ ≤ B) :
    ‖g.jet w v z - g.jet w u z‖ ≤ (δ+B) * |v-u| := by
  have step (r h : ℝ) (hr : s ≤ r) (hh : h ≤ T) (le : r ≤ h) :
      ‖mixed e w φ (ax.point h z)-mixed e w φ (ax.point r z)‖ ≤ B*(h-r) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun τ _ => (along e g.reference w t (ax.velocity z τ)).hasDerivWithinAt)
      (fun τ hτ => bound τ ⟨hr.trans hτ.1,hτ.2.le.trans hh⟩) h (right_mem_Icc.mpr le)
  have he : ‖mixed e w φ (ax.point v z)-mixed e w φ (ax.point u z)‖ ≤ B*|v-u| := by
    rcases le_total u v with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact step u v hu.1 hv.2 h
    · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      exact step v u hv.1 hu.2 h
  rw [jet,jet,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (g.family.time_lipschitz hw hu hv z) he)

/-- Limits on the closed block. Approximations are evaluated at the
actual clamped times, including the reference contribution. -/
def stop (u : ℝ) (i : ℕ) := min u (g.p (g.family.sub i))

theorem stop_mem (hu : u ∈ Icc s T) (i : ℕ) :
    g.stop u i ∈ Icc s (g.p (g.family.sub i)) :=
  ⟨le_min hu.1 (g.family.start _),min_le_right _ _⟩

theorem tends_stop (hu : u ∈ Icc s T) : Tendsto (g.stop u) atTop (𝓝 u) := by
  have lim := (tendsto_const_nhds (x := u)).min
    (g.family.finish.comp g.family.mono.tendsto_atTop)
  rwa [min_eq_left hu.2] at lim

def sample (w : List κ) (u : ℝ) (i : ℕ) (z : Icc lo up) :=
  let x := ax.point (g.stop u i) z
  mixed e w (g.W (g.family.sub i)) x + mixed e w φ x

theorem tends_sample (hw : w.length ≤ N) (hu : u ∈ Icc s T) (z : Icc lo up) :
    Tendsto (fun i => g.sample w u i z) atTop (𝓝 (g.jet w u z)) :=
  (g.family.pointwise hw hu z).add
    (((Composition.smooth e w g.reference).continuous.comp ax.continuous).continuousAt.tendsto.comp
      ((g.tends_stop hu).prodMk_nhds (tendsto_const_nhds (x := z))))

theorem spacing (hu : u ∈ Icc s T) (z : Icc lo up) :
    c * (T-u) ≤ (g.jet [] u z).1.2.1.1 ∧
    b.ℓ ((g.jet [] u z).1.1-U₀) = z.val ax.k ∧
    (g.jet [a] u z).2 = (g.jet [] u z).1.2.1.1 := by
  have h := g.tends_sample (w := []) (Nat.zero_le _) hu z
  have hJ := h.fst_nhds.snd_nhds.fst_nhds.fst_nhds
  have hp := (g.horizon.comp g.family.mono.tendsto_atTop).sub (g.tends_stop hu)
  have app (i) := (g.prefixes (g.family.sub i)).attach _ (g.stop_mem hu i) z
  refine ⟨le_of_tendsto_of_tendsto (hp.const_mul c) hJ
    (Eventually.of_forall fun i => (app i).2.2.1),?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      (b.ℓ.continuous.continuousAt.tendsto.comp (h.fst_nhds.fst_nhds.sub_const U₀))
      tendsto_const_nhds (Eventually.of_forall fun i => (app i).2.2.2.2.2.1)
  · exact tendsto_nhds_unique_of_eventuallyEq
      (g.tends_sample (w := [a]) g.order_pos hu z).snd_nhds hJ
      (Eventually.of_forall fun i => (app i).2.2.2.2.2.2)

theorem positive_spacing (hu : u ∈ Ico s T) (z : Icc lo up) :
    0 < (g.jet [] u z).1.2.1.1 :=
  (mul_pos g.positive (sub_pos.mpr hu.2)).trans_le (g.spacing (Ico_subset_Icc_self hu) z).1


set_option maxHeartbeats 1000000 in
/-- The contact of each smooth approximation may move, and its prefix
may end on either side of the limit time. Compare to the same label at
the clamped time, then pass to a cluster point of the labels. -/
theorem terminal_contact : ∃ z, (g.jet [] T z).1.2.1.1 = 0 := by
  classical
  let sub := g.family.sub
  have hsub : Tendsto sub atTop atTop := g.family.mono.tendsto_atTop
  choose z upper using fun i => (g.prefixes (sub i)).approach
  obtain ⟨x,_,r,mono,lim⟩ := (isCompact_univ : IsCompact (univ : Set (Icc lo up))).tendsto_subseq
    (fun i => mem_univ (z i))
  let j := sub ∘ r
  have hj := hsub.comp mono.tendsto_atTop
  have hT : T ∈ Icc s T := right_mem_Icc.mpr g.openTime.le
  have hp : Tendsto (g.p ∘ j) atTop (𝓝 T) := g.family.finish.comp hj
  have hq : Tendsto (g.stop T ∘ r) atTop (𝓝 T) := (g.tends_stop hT).comp mono.tendsto_atTop
  let Y := fun i => ax.point (g.p (j i)) (z (r i))
  have hy : Tendsto Y atTop (𝓝 (ax.point T x)) :=
    ax.continuous.continuousAt.tendsto.comp (hp.prodMk_nhds lim)
  have hW : Tendsto (fun i => g.W (j i) (Y i)) atTop (𝓝 (g.family.jet [] T x)) := by
    have htime := ((hp.sub hq).abs.const_mul δ)
    have hspace := ((lim.dist (tendsto_const_nhds (x := x))).const_mul ((n+1:ℝ)*δ))
    have center := (g.family.pointwise (w := []) (Nat.zero_le _) hT x).comp mono.tendsto_atTop
    have he := (htime.add hspace).add (center.dist (tendsto_const_nhds (x := g.family.jet [] T x)))
    rw [sub_self,abs_zero,dist_self,dist_self,mul_zero,mul_zero,zero_add,zero_add] at he
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun i => dist_nonneg) _ he
    intro i
    let stop := g.stop T (r i)
    let F := g.W (j i)
    let Q := ax.point stop
    have hstop := g.stop_mem hT (r i)
    have h₁ := time_bound ax (g.family.smooth (j i)) (g.family.bounds (j i))
      (w := []) (Nat.zero_le _) hstop (right_mem_Icc.mpr (g.family.start (j i))) (z (r i))
    have h₂ := space_bound ax (g.family.smooth (j i)) (g.family.bounds (j i))
      (w := []) (Nat.zero_le _) hstop x (z (r i))
    calc
      _ ≤ dist (F (Y i)) (F (Q x)) + dist (F (Q x)) (g.family.jet [] T x) :=
        dist_triangle _ _ _
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        apply (dist_triangle _ (F (Q (z (r i)))) _).trans
        rw [dist_eq_norm (F (Y i)),dist_eq_norm (F (Q _))]
        exact add_le_add h₁ h₂
  have hP := (hW.add (g.reference.continuous.continuousAt.tendsto.comp hy)).fst_nhds.snd_nhds.fst_nhds.fst_nhds
  have hsmall := ((g.horizon.comp hj).sub hp).const_mul ((1+1/20)*c)
  rw [sub_self,mul_zero] at hsmall
  have hle : (g.jet [] T x).1.2.1.1 ≤ 0 :=
    le_of_tendsto_of_tendsto hP hsmall (Eventually.of_forall fun i => upper (r i))
  refine ⟨x,le_antisymm hle ?_⟩
  simpa only [sub_self,mul_zero] using (g.spacing hT x).1

end MixedGraph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {b : Normal.Symbols ι E} {K : Set (Q ι E)}
    {φ : D → Q ι E × ℝ} {U₀ : E} {c : ℝ} {Tᵢ : ℕ → ℝ} {field : ℕ → D → E}
    {S : Q ι E → LocalEnergy.Form E} {U : ℕ → D → E}
    {k ν : ℕ} {L M H : ℝ} {aux : Reg.Region e t (Axes.origin e t) ax.L E k ν L}
    {μ : MeasureTheory.Measure (ℝ × Icc lo up)} {data V : D → E}

set_option maxHeartbeats 1500000 in
/-- Identify the zero-order jet with the physical solution on the same
subsequence. In particular its spacing is reciprocal to the physical
derivative of the amplitude. -/
theorem classical_mixed_jets (g : MixedGraph ax b K U₀ φ field Tᵢ s T c δ N)
    (hs : 0 ≤ s) (test : UniformTest b S K M H) (compact : IsCompact K)
    (sol : ClassicalLimit ax aux μ data (fun i => Reg.full θ s (U i) (field i)) T V)
    (jets : ∀ x, θ x ∈ Ioo 0 T → LocalJets (fun i => Reg.full θ s (U i) (field i)) x) :
    ∃ C > 0, ∀ u ∈ Ioo s T, ∀ z, let q := (g.jet [] u z).1
      let X := ax.labelLine u z (g.jet [] u z).2
      q ∈ K ∧ q.1 = V X ∧ q.2.1.1*b.ℓ (directional e a V X) = 1 ∧
      q.2.1.1*‖directional e a V X‖ ≤ C ∧
      ∀ j, q.2.1.1*‖directional e (y j) V X‖ ≤ C := by
  let r := g.family.sub
  obtain ⟨C,hC,transfer⟩ := TerminalUpgrade.graph_regular_limit (s := s)
    (U := U ∘ r) (W := field ∘ r) test compact (sol.subseq_actual jets g.family.mono)
    (fun x hx => (jets x hx).subseq_actual g.family.mono)
  refine ⟨C,hC,?_⟩
  intro u hu z q X
  have h₀ := g.tends_sample (w := []) (Nat.zero_le _) (Ioo_subset_Icc_self hu) z
  let F := fun i => g.sample [] u i z
  have live : ∀ᶠ i in atTop, u < g.p (r i) :=
    (g.family.finish.comp g.family.mono.tendsto_atTop).eventually (lt_mem_nhds hu.2)
  obtain ⟨hk,hv,_,inv,hx,hy⟩ := transfer hu hs z
    (φ := fun i => (F i).2) h₀.snd_nhds (q := fun i => (F i).1) h₀.fst_nhds
    (m := 0) (by
      filter_upwards [live] with i hi
      have ha := (g.prefixes (r i)).attach u ⟨hu.1.le,hi.le⟩ z
      have eq : F i = g.W (r i) (ax.point u z) + φ (ax.point u z) := by
        change g.W (r i) (ax.point (min u (g.p (r i))) z) + φ (ax.point (min u (g.p (r i))) z) = _
        rw [min_eq_left hi.le]
      rw [eq]
      exact ⟨ha.1,ha.2.1,ha.2.2.2.1.le,ha.2.2.2.1,ha.2.2.2.2.1⟩)
  exact ⟨hk,hv,inv,hx,hy⟩

end
end Cusp.FullMixed

#print axioms Cusp.FullMixed.smooth_approximation_mixed_jets
#print axioms Cusp.FullMixed.classical_mixed_jets
#print axioms Cusp.FullMixed.MixedGraph.terminal_contact
#print axioms Cusp.FullMixed.MixedGraph.time_derivative
#print axioms Cusp.FullMixed.MixedGraph.spatial_derivative
