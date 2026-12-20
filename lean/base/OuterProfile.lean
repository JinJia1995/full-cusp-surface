import OuterInverse
import PreReference
import SideGap
import RestartCut

/-!
# A smooth exterior field through first compression

Choose two nearby labels so that the whole interval between them
still maps inside the excluded spatial interval for all nearby times.
Every exterior point then has just one initial label. We cut off this
label in both time and space before evaluating the initial profile.
The cutoffs equal one on a neighborhood of the closed exterior region,
so the original physical equation holds there.
-/
namespace Cusp.Reg
open Set Filter Normal SimpleWave Strip
open scoped ContDiff Topology

variable {w : ℝ → ℝ} {x₀ : ℝ}

/-- The removed labels stay near the center even when their images
cease to be ordered. Thus every preimage of an exterior point belongs
to one of the two rays. -/
theorem outer_window (hw : ContDiff ℝ ∞ w) (wave : Plane.Compression w x₀)
    (tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0) (d : ℝ) (hd : 0 < d) :
    let T := Plane.T w x₀
    let center := Plane.X w T x₀
    ∃ u v c δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s-T| ≤ δ →
      OuterSlice w u v s c ∧ ∀ p : ℝ, d ≤ |p-center| →
        (p < Plane.X w s u ∨ Plane.X w s v < p) ∧
          ∀ q, Plane.X w s q = p → q ∈ Iic u ∪ Ici v := by
  intro T center
  have hc : Continuous (fun z : ℝ × ℝ => Plane.X w z.1 z.2) :=
    continuous_snd.add (continuous_fst.mul (hw.continuous.comp continuous_snd))
  have near : ∀ᶠ z : ℝ × ℝ in 𝓝 (T,x₀), |Plane.X w z.1 z.2 - center| < d := by
    have h := (hc.tendsto (T,x₀)).eventually (Metric.ball_mem_nhds center hd)
    simpa only [Metric.mem_ball,Real.dist_eq] using h
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp near
  let u := x₀-r
  let v := x₀+r
  have hu : u < x₀ := sub_lt_self _ hr
  have hv : x₀ < v := lt_add_of_pos_right _ hr
  have hz := wave.terminal_zero
  rw [wave.spacing] at hz
  obtain ⟨c,δ,_,hδ,slices⟩ := outer_near (hw.of_le (by simp)) tail
    wave.time_pos hz wave.strict hu hv
  refine ⟨u,v,c,min δ r,lt_min hδ hr,?_⟩
  intro s hs
  refine ⟨slices s (hs.trans (min_le_left _ _)),?_⟩
  have inside (q : ℝ) (hq : q ∈ Icc u v) : |Plane.X w s q - center| < d := by
    apply hball (x := (s,q))
    rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
    refine ⟨hs.trans (min_le_right _ _),abs_le.mpr ?_⟩
    change x₀-r ≤ q ∧ q ≤ x₀+r at hq
    constructor <;> linarith only [hq.1,hq.2]
  intro p hp
  constructor
  · have left := (abs_lt.mp (inside u (left_mem_Icc.mpr (hu.trans hv).le))).1
    have right := (abs_lt.mp (inside v (right_mem_Icc.mpr (hu.trans hv).le))).2
    rw [abs_eq_max_neg,le_max_iff] at hp
    rcases hp with hp | hp
    · right
      linarith only [hp,right]
    · left
      linarith only [hp,left]
  · intro q hq
    by_cases hl : q ≤ u
    · exact Or.inl hl
    by_cases hh : v ≤ q
    · exact Or.inr hh
    have bad := inside q ⟨le_of_not_ge hl,le_of_not_ge hh⟩
    rw [hq] at bad
    exact (not_lt.mpr hp bad).elim

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {θ l : D →L[ℝ] ℝ}

/-- Cut off a label that is known to be smooth only in an exterior
window. We leave room on each side of the cutoff for a germ identity. -/
theorem outer_cut (θ l : D →L[ℝ] ℝ) (T center : ℝ) {ρ d : ℝ}
    (hρ : 0 < ρ) (hd : 0 < d) (q : D → ℝ)
    (locality : ∀ x, |θ x-T| < ρ → d/8 ≤ |l x-center| → ContDiffAt ℝ ∞ q x)
    (plane : ∀ x y, θ x = θ y → l x = l y → q x = q y) :
    ∃ Q : D → ℝ, ContDiff ℝ ∞ Q ∧
      (∀ x y, θ x = θ y → l x = l y → Q x = Q y) ∧
      ∀ x, |θ x-T| ≤ ρ/8 → d ≤ |l x-center| → Q =ᶠ[𝓝 x] q := by
  let cut := fun z => (1 - restartCut θ T (ρ/2) z) * restartCut l center (d/2) z
  let Q := fun z => cut z * q z
  have smooth : ContDiff ℝ ∞ cut :=
    (contDiff_const.sub (restartCut_smooth θ T (half_pos hρ))).mul
      (restartCut_smooth l center (half_pos hd))
  have time : Continuous (fun z => |θ z-T|) := (θ.continuous.sub continuous_const).abs
  have space : Continuous (fun z => |l z-center|) := (l.continuous.sub continuous_const).abs
  refine ⟨Q,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro x
    by_cases ht : |θ x-T| < ρ
    · by_cases hx : d/8 ≤ |l x-center|
      · exact smooth.contDiffAt.mul (locality x ht hx)
      have small : |l x-center| < d/2/2 := by linarith only [hx,hd]
      have eq : Q =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(space.tendsto x).eventually (gt_mem_nhds small)] with z hz
        dsimp only [Q,cut]
        rw [restartCut_zero (half_pos hd) (le_of_lt hz),mul_zero,zero_mul]
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq eq
    · have large : ρ/2 < |θ x-T| := (half_lt_self hρ).trans_le (le_of_not_gt ht)
      have eq : Q =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(time.tendsto x).eventually (lt_mem_nhds large)] with z hz
        dsimp only [Q,cut]
        rw [restartCut_one (half_pos hρ) (le_of_lt hz),sub_self,zero_mul,zero_mul]
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq eq
  · intro x y ht hl
    simp only [Q,cut,restartCut,ht,hl,plane x y ht hl]
  · intro x ht hx
    have small : |θ x-T| < ρ/2/2 := by linarith only [ht,hρ]
    have large : d/2 < |l x-center| := (half_lt_self hd).trans_le hx
    filter_upwards [(time.tendsto x).eventually (gt_mem_nhds small),
      (space.tendsto x).eventually (lt_mem_nhds large)] with z h₁ h₂
    dsimp only [Q,cut]
    rw [restartCut_zero (half_pos hρ) (le_of_lt h₁),restartCut_one (half_pos hd) (le_of_lt h₂),
      sub_zero,one_mul,one_mul]

variable [CompleteSpace D] {ι κ E : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {e : κ → D} {t a : κ} {y : ι → κ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E}

/-- The same smooth exterior field solves every compatible comparison
system, independently of its choice of moving cell. -/
theorem outer_profile (ax : Axes e t a y θ l lo up R) (wave : Datum b A f w x₀)
    (tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0) (d : ℝ) (hd : 0 < d) :
    let T := Plane.T w x₀
    let center := Plane.X w T x₀
    ∃ σ : ℝ, 0 < σ ∧ ∃ O : D → E, ContDiff ℝ ∞ O ∧
      (∀ x y, θ x = θ y → l x = l y → O x = O y) ∧
      ∀ x, |θ x-T| ≤ σ → d ≤ |l x-center| →
        (∃ q, O x = f q) ∧
        (∀ q, Plane.X w (θ x) q = l x → O x = f q) ∧
        ∀ {k N : ℕ} {B : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D}
          (region : Region e t o L E k N B),
          region.Compatible a y b A → Solves e t region.dir region.C O x := by
  intro T center
  obtain ⟨u,v,c,ρ,hρ,window⟩ :=
    outer_window wave.speed wave.compression tail (d/8) (by positivity)
  let q := outerCoord w u v θ l
  have inv (x : D) (ht : |θ x-T| < ρ) (hx : d/8 ≤ |l x-center|) :
      ContDiffAt ℝ ∞ q x ∧
        ∀ᶠ z in 𝓝 x, q z ∈ Iic u ∪ Ici v ∧ Plane.X w (θ z) (q z) = l z := by
    have time : Continuous (fun z => |θ z-T|) := (θ.continuous.sub continuous_const).abs
    have near : ∀ᶠ z in 𝓝 x, OuterSlice w u v (θ z) c := by
      filter_upwards [(time.tendsto x).eventually (gt_mem_nhds ht)] with z hz
      exact (window (θ z) (le_of_lt hz)).1
    exact outer_local wave.speed near ((window (θ x) ht.le).2 (l x) hx).1
  have plane (x y : D) (ht : θ x = θ y) (hl : l x = l y) : q x = q y := by
    simp only [q,outerCoord,ht,hl]
  obtain ⟨Q,smooth,flat,germ⟩ :=
    outer_cut θ l T center hρ hd q (fun x ht hx => (inv x ht hx).1) plane
  refine ⟨ρ/8,by positivity,f ∘ Q,wave.smooth.comp smooth,
    fun x y ht hl => congrArg f (flat x y ht hl),?_⟩
  intro x ht hx
  have short : |θ x-T| < ρ := by linarith only [ht,hρ]
  have far : d/8 ≤ |l x-center| := by linarith only [hx,hd]
  have cut := germ x ht hx
  have roots := (inv x short far).2
  obtain ⟨slice,image⟩ := window (θ x) short.le
  refine ⟨⟨Q x,rfl⟩,?_,?_⟩
  · intro p hp
    apply congrArg f
    rw [cut.eq_of_nhds]
    exact slice.monotone.injOn roots.self_of_nhds.1 ((image _ far).2 p hp)
      (roots.self_of_nhds.2.trans hp.symm)
  · intro k N B o L region eqn
    apply eqn.plane ax wave smooth
    · filter_upwards [cut,roots] with z hz hz'
      rw [hz]
      exact hz'.2
    · rw [cut.eq_of_nhds]
      exact slice.positive.trans_le (slice.spacing _ roots.self_of_nhds.1)

end Cusp.Reg
