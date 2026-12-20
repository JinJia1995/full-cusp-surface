import FiniteSpeed
import RestartCut

/-!
# Agreement of a solution with the two comparison fields

The physical solution is given only up to the open time T. To compare
its germ with the restarted field, we take a smooth representative on
a slightly larger interval containing both the restart and the chosen
endpoint in its interior. This also covers the case when they coincide.
-/
namespace Cusp.Reg
open Set Filter Frame Normal SimpleWave Strip StripNorm Chain
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {ν : ℝ} {U V : D → E}

theorem Region.Physical.congr {x : D} (h : aux.Physical U x) (same : V =ᶠ[𝓝 x] U) :
    aux.Physical V x := by
  refine ⟨same.eq_of_nhds.symm ▸ h.1,?_⟩
  filter_upwards [h.2,same,same.fderiv (𝕜 := ℝ)] with z hz value grad
  simpa only [directional,value,grad] using hz

set_option maxHeartbeats 1000000 in
theorem Geometry.arc_propagation [Fintype ι] [DecidableEq κ] [Fintype κ]
    (geo : Geometry ax aux b A ν) {p d ε s r T : ℝ}
    (hd : 0 < d) (he : 0 < ε) (hs : 0 < s) (hr : s < r) (ht : s < T) (last : T ≤ r)
    (old : Tube ax aux 0 s U) (new : Tube ax aux (s-ε) (r+ε) V)
    (P : E) (trace : ∀ x, θ x = s → V x = modify (restartCut l p d) P U x)
    {field : D → E} (smooth : ∀ x, θ x ∈ Ioo 0 T → ContDiffAt ℝ ∞ field x)
    (per : ∀ i, Function.Periodic field (ax.period i))
    (early : ∀ x, θ x ∈ Ioc 0 s → field x = U x)
    (seam : ∀ x, θ x = s → field =ᶠ[𝓝 x] U)
    (phys : ∀ x, θ x ∈ Ico s T → aux.Physical field x) (v : Ico s T) :
    (∀ x, θ x = s → Related κ n (prefixField θ (e t) s T field v) U x) ∧
    (∀ x, θ x ∈ Icc s (v : ℝ) → d+ν*|θ x-s| < |l x-p| →
      Related κ n (prefixField θ (e t) s T field v) V x) := by
  constructor
  · intro x hx
    have mem : θ x ∈ Icc s (v : ℝ) := hx.symm ▸ left_mem_Icc.mpr v.property.1
    exact Or.inl ((prefixField_germ θ (e t) s T field v hs mem).trans (seam x hx))
  obtain ⟨q,ql,qs⟩ := exists_between (max_lt hs (sub_lt_self s he))
  obtain ⟨q0,qε⟩ := max_lt_iff.mp ql
  have gap : max s (v : ℝ) < min T (r+ε) :=
    max_lt (lt_min ht (hr.trans (lt_add_of_pos_right _ he)))
      (lt_min v.property.2 ((v.property.2.trans_le last).trans (lt_add_of_pos_right _ he)))
  obtain ⟨w,wl,wu⟩ := exists_between gap
  obtain ⟨sw,vw⟩ := max_lt_iff.mp wl
  obtain ⟨wT,wε⟩ := lt_min_iff.mp wu
  let j : Ico q T := ⟨w,(qs.trans sw).le,wT⟩
  let W := prefixField θ (e t) q T field j
  have germ {z : D} (hz : θ z ∈ Icc q w) : W =ᶠ[𝓝 z] field :=
    prefixField_germ θ (e t) q T field j q0 hz
  have wide : Tube ax aux q w W := by
    refine ⟨prefixField_smooth ax.time q0 smooth j,?_,?_⟩
    · intro i
      have fixed : θ (ax.period i) = 0 := by simp [Axes.period,ax.horizontal]
      exact prefixField_periodic fixed (per i) j
    intro z hz
    rcases lt_or_ge (θ z) s with before | after
    · have middle : θ z ∈ Ioo 0 s := ⟨q0.trans_le hz.1,before⟩
      have local_eq : field =ᶠ[𝓝 z] U := by
        filter_upwards [(θ.continuous.tendsto z).eventually (isOpen_Ioo.mem_nhds middle)]
          with y hy
        exact early y ⟨hy.1,hy.2.le⟩
      exact (old.phys z (Ioo_subset_Icc_self middle)).congr ((germ hz).trans local_eq)
    · exact (phys z ⟨after,hz.2.trans_lt wT⟩).congr (germ hz)
  have restart := new.restrict (Icc_subset_Icc qε.le wε.le)
  have same (z : D) (hz : θ z = s) (far : d ≤ |l z-p|) : W z = V z := by
    have h : θ z ∈ Icc q w := by rw [hz]; exact ⟨qs.le,sw.le⟩
    rw [(germ h).eq_of_nhds,(seam z hz).eq_of_nhds,trace z hz,
      modify_one P U (restartCut_one hd far)]
  intro x hx far
  have inner : θ x ∈ Ioo q w := ⟨qs.trans_le hx.1,hx.2.trans_lt vw⟩
  have outside := geo.outside wide restart ⟨qs,sw⟩ same inner far
  have common := (prefixField_germ θ (e t) s T field v hs hx).trans
    (germ (Ioo_subset_Icc_self inner)).symm
  exact Or.inl (common.trans outside)

end Cusp.Reg
