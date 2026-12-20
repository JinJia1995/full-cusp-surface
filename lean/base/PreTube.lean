import GlobalTube
import PreReference
import SlabFlow

/-!
# The plane solution on a neighborhood of the initial time interval

The time change agrees locally with the identity at every time from
zero to the restart. At the two endpoints this leaves a positive margin
on either side. Throughout the enlarged interval the inverse therefore
solves the physical equation. This margin also gives equality of germs
for any other solution with the same initial profile.
-/
namespace Cusp.Reg
open Set Filter Normal SimpleWave Strip
open scoped ContDiff Topology

/-- One positive extension works at both ends, including when h = 0. -/
theorem pre_clock {α T h : ℝ} (ha : 0 < α) (hh : h ∈ Ico 0 T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc (-ε) (h+ε), preTime α T h =ᶠ[𝓝 s] id := by
  have room (s : ℝ) (hs : s ∈ Icc 0 h) :
      ∀ᶠ z in 𝓝 s, preTime α T h =ᶠ[𝓝 z] id :=
    eventually_eventually_nhds.mpr (preTime_germ ha hh hs)
  obtain ⟨u,hu,left⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (room 0 (left_mem_Icc.mpr hh.1))
  obtain ⟨v,hv,right⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (room h (right_mem_Icc.mpr hh.1))
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro s hs
  rcases le_total s 0 with neg | pos
  · apply left
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonpos neg]
    linarith only [hs.1,min_le_left u v]
  rcases le_total s h with before | after
  · exact preTime_germ ha hh ⟨pos,before⟩
  · apply right
    rw [Metric.mem_closedBall,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr after)]
    linarith only [hs.2,min_le_right u v]

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {ν : ℝ} {f : ℝ → E} {w : ℝ → ℝ} {x₀ α h : ℝ}

theorem Geometry.pre_tube (geo : Geometry ax pre b A ν) (wave : Datum b A f w x₀)
    (ha : 0 < α) (upper : ∀ q, α * deriv w q ≤ 1)
    (hh : h ∈ Ico 0 (Plane.T w x₀)) (range : ∀ q, f q ∈ pre.sys.W) :
    ∃ ε : ℝ, 0 < ε ∧ Tube ax pre (-ε) (h+ε) (f ∘ preLabel w x₀ α h θ l) ∧
      ∀ x, θ x = 0 → (f ∘ preLabel w x₀ α h θ l) x = f (l x) := by
  letI := ax.finite_of_span geo.span
  letI := FiniteDimensional.complete ℝ D
  let q := preLabel w x₀ α h θ l
  have smooth := preLabel_smooth θ l wave.speed wave.compression ha upper hh
  obtain ⟨ε,hε,clock⟩ := pre_clock ha hh
  have root (x : D) : Plane.X w (preTime α (Plane.T w x₀) h (θ x)) (q x) = l x :=
    Function.rightInverse_invFun
      (pre_inverse wave.compression ha upper (preTime_range ha hh (θ x))).1.2 (l x)
  refine ⟨ε,hε,⟨wave.smooth.comp smooth,?_,?_⟩,?_⟩
  · intro i x
    simp only [Function.comp_apply,preLabel,map_add,(ax.common_period i).1,
      (ax.common_period i).2,add_zero]
  · intro x hx
    refine ⟨range (q x),geo.law.plane ax wave smooth ?_ ?_⟩
    · filter_upwards [(θ.continuous.tendsto x).eventually (clock (θ x) hx)] with z hz
      have eq := root z
      rw [hz,id_eq] at eq
      exact eq
    · have time := preTime_range ha hh (θ x)
      rw [(clock (θ x) hx).eq_of_nhds,id_eq] at time
      exact (pre_inverse wave.compression ha upper time).2 (q x)
  · intro x ht
    have hx : θ x ∈ Icc 0 h := ht.symm ▸ left_mem_Icc.mpr hh.1
    have eq : Plane.X w (θ x) (q x) = l x :=
      (preLabel_germ θ l wave.compression ha upper hh hx).eq_of_nhds
    have label : q x = l x := by simpa only [Plane.X,ht,zero_mul,add_zero] using eq
    exact congrArg f label

/-- Compare the fields on the intersection of their enlarged time
intervals. This gives a full neighborhood even at time zero. -/
theorem Geometry.zero_profile [DecidableEq κ] [Fintype κ]
    (geo : Geometry ax pre b A ν) (wave : Datum b A f w x₀)
    (ha : 0 < α) (upper : ∀ q, α * deriv w q ≤ 1)
    (hh : h ∈ Ico 0 (Plane.T w x₀)) (range : ∀ q, f q ∈ pre.sys.W)
    {ε : ℝ} {V : D → E} (hε : 0 < ε) (sol : Tube ax pre (-ε) (h+ε) V)
    (init : ∀ x, θ x = 0 → V x = f (l x)) :
    ∀ x, θ x ∈ Icc 0 h → V =ᶠ[𝓝 x] f ∘ preLabel w x₀ α h θ l := by
  obtain ⟨δ,hδ,plane,trace⟩ := geo.pre_tube wave ha upper hh range
  let m := min ε δ
  have hm : 0 < m := lt_min hε hδ
  have order : -m < h+m := by linarith only [hm,hh.1]
  have start : (0 : ℝ) ∈ Icc (-m) (h+m) := ⟨neg_nonpos.mpr hm.le,add_nonneg hh.1 hm.le⟩
  have sub {r : ℝ} (hr : m ≤ r) : Icc (-m) (h+m) ⊆ Icc (-r) (h+r) :=
    Icc_subset_Icc (neg_le_neg hr) (add_le_add_left hr h)
  intro x hx
  have near : θ x ∈ Ioo (-m) (h+m) :=
    ⟨by linarith only [hm,hx.1],by linarith only [hm,hx.2]⟩
  filter_upwards [(θ.continuous.tendsto x).eventually (isOpen_Ioo.mem_nhds near)] with z hz
  have slab := Ioo_subset_Icc_self hz
  have between : Icc (min 0 (θ z)) (max 0 (θ z)) ⊆ Icc (-m) (h+m) :=
    Icc_subset_Icc (le_min start.1 slab.1) (max_le start.2 slab.2)
  exact propagate_band ax pre.zeroOrder pre.chart.normal geo.speed geo.nonneg geo.span
    sol.smooth plane.smooth sol.per plane.per order start z slab one_pos
    (fun w hw _ => sol.phys w (sub (min_le_left ε δ) (between hw)))
    (fun w hw _ => plane.phys w (sub (min_le_right ε δ) (between hw)))
    (fun w hw _ => (init w hw).trans (trace w hw).symm)

end Cusp.Reg
