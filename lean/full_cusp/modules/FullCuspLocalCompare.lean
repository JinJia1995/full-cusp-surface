import FullCuspLocalBox
import FullCuspPatch

/-!
# Comparison in the neighborhood of one point of the roof

Choose a small positive time step h before a point p. To compare near
p we only need initial agreement in a ball of radius 4νh on that
earlier slice. A slight widening of the backward cone keeps the top
of the energy box in the open domain.
-/
namespace Cusp.FullRestart
open Set Filter Cartesian FullAtlas FullBoundary Chain FullAtlas.Overlap
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Problem n E} {M : E → LocalEnergy.Form E} {ν L s : ℝ}
  {W : Set E} {R : Y n → ℝ} {p : Space n} {U V : Space n → E}


@[simp] theorem undo (s : ℝ) (p : Space n) : translation s (translation (-s) p) = p := by
  simp [translation,← add_assoc]

theorem time_dist (q p : Space n) : |time n q - time n p| ≤ dist q p := by
  rw [← Real.dist_eq]
  exact dist_le_pi_dist _ _ none

theorem latitude (q p : Space n) : dist (transverse q) (transverse p) ≤ dist q p := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  exact dist_le_pi_dist _ _ (some j.succ)

theorem local_box {h : ℝ} (hold : time n p = s+h) (hh : 0 < h)
    (hs : 0 < s) (hn : 1 ≤ ν) (hL : 0 ≤ L) (small : L*ν < 1)
    (slope : ∀ y z, R y - R z ≤ L * dist y z)
    {q : Space n} (near : q ∈ Metric.ball p (h/2)) (live : q ∈ below R) :
    let z := translation (-s) q
    0 < time n z ∧ ∃ l r : Strip.Point n,
      (∀ j, l j + ν*time n z < Overlap.π j z ∧ Overlap.π j z < r j - ν*time n z) ∧
      ∀ x ∈ block l r ν (time n z), translation s x ∈ Metric.ball p (4*ν*h) ∧
        translation s x ∈ below R ∧ 0 < time n (translation s x) := by
  let z := translation (-s) q
  have hv := zero_lt_one.trans_le hn
  have eq : time n z = time n q - s := by simp [z,sub_eq_add_neg]
  have close := abs_lt.mp ((time_dist q p).trans_lt (Metric.mem_ball.mp near))
  have start : 0 < time n z := by linarith [close.1]
  have short : time n z < 2*h := by linarith [close.2]
  let T := fun y => R y - s
  have top : time n z < T (transverse z) := by
    simp only [T,eq,z,shift_transverse]
    linarith [live.2, show time n (translation (-s) q) = time n q - s from eq]
  have event : ∀ᶠ d : ℝ in 𝓝[>] 0, L*d < T (transverse z) - time n z ∧ d < h := by
    have hl : Tendsto (fun d : ℝ => L*d) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const.mul continuous_id : Continuous (fun d : ℝ => L*d)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    exact (hl.eventually (gt_mem_nhds (sub_pos.mpr top))).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hh))
  obtain ⟨d,⟨margin,size⟩,hd⟩ := (event.and self_mem_nhdsWithin).exists
  change 0 < d at hd
  have lip (y u) : T y - T u ≤ L*dist y u := by
    simpa only [T,sub_sub_sub_cancel_right] using slope y u
  have bl := block_below (p := z) hv hL small lip hd margin
  refine ⟨start,fun j => Overlap.π j z - (ν*time n z+d),fun j => Overlap.π j z + (ν*time n z+d),?_,?_⟩
  · intro j
    change Overlap.π j z - (ν*time n z+d) + ν*time n z < Overlap.π j z ∧
      Overlap.π j z < Overlap.π j z + (ν*time n z+d) - ν*time n z
    constructor <;> linarith
  · intro x hx
    have hx' := bl hx
    have tx : time n x ∈ Icc 0 (time n z) := hx.1
    have pos : 0 < time n (translation s x) := by rw [time_shift];linarith [tx.1]
    refine ⟨?_,⟨pos.le,?_⟩,pos⟩
    · have hdist : dist (translation s x) q ≤ ν*time n z + d := by
        apply (dist_pi_le_iff (by positivity : 0 ≤ ν*time n z+d)).mpr
        intro j
        rw [Real.dist_eq,abs_le]
        cases j with
        | none =>
          change -(ν*time n z+d) ≤ time n (translation s x)-time n q ∧
            time n (translation s x)-time n q ≤ ν*time n z+d
          rw [time_shift x s]
          constructor <;> linarith [tx.1,tx.2,le_mul_of_one_le_left start.le hn]
        | some j =>
          have bound := hx.2 j
          change Overlap.π j z - (ν*time n z+d) + ν*time n x ≤ Overlap.π j x ∧
            Overlap.π j x ≤ Overlap.π j z + (ν*time n z+d) - ν*time n x at bound
          have e₁ : translation s x (some j) = Overlap.π j x := by
            simp [translation,Cartesian.e,Overlap.π]
          have e₂ : q (some j) = Overlap.π j z := by simp [z,translation,Cartesian.e,Overlap.π]
          rw [e₁,e₂]
          constructor <;> linarith [bound.1,bound.2,mul_nonneg hv.le tx.1]
      apply Metric.mem_ball.mpr
      apply (dist_triangle _ q _).trans_lt
      linarith [mul_lt_mul_of_pos_left short hv,le_mul_of_one_le_left hh.le hn,Metric.mem_ball.mp near]
    · rw [time_shift,shift_transverse]
      exact (lt_sub_iff_add_lt.mp hx'.2)


variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
theorem match_ball (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (safe : W ⊆ Q.Ω) (hn : 1 ≤ ν) (speed : SpeedBound Q M W ν)
    (hL : 0 ≤ L) (small : L*ν < 1) (slope : ∀ y z, R y - R z ≤ L * dist y z)
    (sol : Overlap.Classical Q.A Q.D W R U)
    {h : ℝ} (hold : time n p = s+h) (hh : 0 < h) (hs : 0 < s)
    (new : ∀ x ∈ Metric.ball p (4*ν*h),
      V x ∈ Q.Ω ∧ ContDiffAt ℝ 1 V x ∧ equation Q.A Q.D V x ∧
      (time n x = s → x ∈ below R → V x = U x)) :
    Overshoot Q R U p := by
  refine ⟨h/2,by positivity,V,?_⟩
  intro q near
  obtain ⟨_,reg,law,_⟩ := new q (Metric.ball_subset_ball
    (show h/2 ≤ 4*ν*h by nlinarith) near)
  refine ⟨reg,law,?_⟩
  intro live
  obtain ⟨pos,l,r,interior,good⟩ := local_box hold hh hs hn hL small slope near live
  suffices eq : (U ∘ translation s) (translation (-s) q) =
      (V ∘ translation s) (translation (-s) q) by simpa using eq.symm
  apply slab_compare sys hn speed pos interior
  intro x hx
  obtain ⟨mem,here,late⟩ := good x hx
  obtain ⟨inside,reg',eq',agree⟩ := new _ mem
  have regU := sol.smooth.contDiffAt (domain_nhds sol.top here late)
  have tr : ContDiffAt ℝ 1 (translation s) x := contDiffAt_id.add contDiffAt_const
  exact ⟨sol.safe here,safe (sol.safe here),inside,regU.comp x tr,reg'.comp x tr,
    shift_equation (Q := Q) regU (sol.pde _ here late),
    shift_equation (Q := Q) reg' eq',fun hz => (agree (by rw [time_shift,hz,zero_add]) here).symm⟩

end
end Cusp.FullRestart
