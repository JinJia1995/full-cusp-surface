import MHDFourCusp.TiltedChartCubic

/-!
# First-order expansion in the tilted clock, uniformly over labels

The linear term comes from the actual time jet. The cone fixes its
sign, even at a label that never minimized the spacing before T.
The remainder is quadratic without any regularity hypothesis at T.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open PressureRows (Chart)
open Divergence (dt)
open scoped ContDiff

variable {a b : Strip.Point 2} {q : Chart} {F : Point → Point} {v : Icc a b → Q}
    {s₀ T ε B : ℝ} {G : Icc a b → ℝ} {m : ℝ → ℝ} {i : Family}

private theorem quadratic_time {f : ℝ → ℝ} {z r : ℝ}
    (hb : 0 ≤ B) (hl : Tendsto f (𝓝[<] T) (𝓝 z))
    (hd : ∀ t ∈ Ico s₀ T, DifferentiableAt ℝ f t ∧ |deriv f t - r| ≤ B*(T-t))
    (s : ℝ) (hs : s ∈ Ico s₀ T) :
    |f s-z + (T-s)*r| ≤ B*(T-s)^2 := by
  let g : ℝ → ℝ := fun t => f t - t*r
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have hg : Tendsto g (𝓝[<] T) (𝓝 (z-T*r)) := hl.sub (ht.mul_const r)
  have eq : f s-z+(T-s)*r = g s-(z-T*r) := by unfold g; ring
  rw [eq,← Real.norm_eq_abs]
  apply le_of_tendsto ((tendsto_const_nhds (x := g s)).sub hg).norm
  filter_upwards [Ioo_mem_nhdsLT hs.2] with u hu
  have step (t) (h : t ∈ Icc s u) :
      HasDerivAt g (deriv f t-r) t ∧ ‖deriv f t-r‖ ≤ B*(T-s) := by
    obtain ⟨d,e⟩ := hd t ⟨hs.1.trans h.1,h.2.trans_lt hu.2⟩
    refine ⟨?_,(Real.norm_eq_abs _).le.trans (e.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left h.1 T) hb))⟩
    simpa only [one_mul] using d.hasDerivAt.sub ((hasDerivAt_id' t).mul_const r)
  have bound := (convex_Icc (𝕜 := ℝ) s u).norm_image_sub_le_of_norm_deriv_le
    (f := g) (C := B*(T-s)) (fun t h => (step t h).1.differentiableAt)
    (fun t h => by rw [(step t h).1.deriv]; exact (step t h).2)
    (left_mem_Icc.mpr hu.1.le) (right_mem_Icc.mpr hu.1.le)
  rw [norm_sub_rev,Real.norm_eq_abs (u-s),abs_of_pos (sub_pos.mpr hu.1)] at bound
  rw [sq,← mul_assoc]
  exact bound.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2.le s)
    (mul_nonneg hb (sub_nonneg.mpr hs.2.le)))

theorem time_trace
    (h : LastSpacing i ε s₀ T (fun s (y : Icc a b) => q.J (F (atLabel s y))) m G)
    (hT : s₀ < T) (he : 0 < ε) (hb : 0 ≤ B)
    (near : ∀ s ∈ Ico s₀ T, ∀ y : Icc a b, ContDiffAt ℝ ∞ (state q ∘ F) (atLabel s y))
    (hv : TendstoUniformly
      (fun s (y : Icc a b) => jet [none] (state q ∘ F) (atLabel s y)) v (𝓝[<] T))
    (err : ∀ s ∈ Ico s₀ T, ∀ y : Icc a b,
      ‖v y - jet [none] (state q ∘ F) (atLabel s y)‖ ≤ B*(T-s)) (y : Icc a b) :
    let J := fun s => q.J (F (atLabel s y))
    let d := (v y).2.1.1
    (∀ᶠ s in 𝓝[<] T, DifferentiableAt ℝ J s) ∧ Tendsto (deriv J) (𝓝[<] T) (𝓝 d) ∧
      d < 0 ∧ clockFactor i*ε ≤ -d ∧ -d ≤ fastFactor i*ε ∧
      ∀ s ∈ Ico s₀ T, |J s-G y + (T-s)*d| ≤ B*(T-s)^2 := by
  intro J d
  let V := fun s => (jet [none] (state q ∘ F) (atLabel s y)).2.1.1
  have hd (s : ℝ) (hs : s ∈ Ico s₀ T) : HasDerivAt J (V s) s := by
    have ht : HasDerivAt (fun u => atLabel u y) dt s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const dt).add_const (Cartesian.spatial 2 y)
    have l := (near s hs y).differentiableAt (by simp) |>.hasFDerivAt
    have full := l.comp_hasDerivAt s ht
    let j := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
    exact j.hasFDerivAt.comp_hasDerivAt s full
  have hdiff : ∀ᶠ s in 𝓝[<] T, DifferentiableAt ℝ J s := by
    filter_upwards [Ico_mem_nhdsLT hT] with s hs using (hd s hs).differentiableAt
  have hlim : Tendsto (deriv J) (𝓝[<] T) (𝓝 d) := by
    refine (hv.tendsto_at y).snd_nhds.fst_nhds.fst_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hT] with s hs using (hd s hs).deriv.symm
  have qd : ∀ s ∈ Ico s₀ T, |J s-G y + (T-s)*d| ≤ B*(T-s)^2 := by
    refine quadratic_time hb (h.limit.tendsto_at y) ?_
    intro s hs
    refine ⟨(hd s hs).differentiableAt,?_⟩
    rw [(hd s hs).deriv,abs_sub_comm,← Real.norm_eq_abs]
    let w := v y - jet [none] (state q ∘ F) (atLabel s y)
    exact (norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans ((norm_snd_le w).trans (err s hs y)))
  have bounds (s : ℝ) (hs : s ∈ Ico s₀ T) :
      clockFactor i*ε-B*(T-s) ≤ -d ∧ -d ≤ fastFactor i*ε+B*(T-s) := by
    have close := abs_le.mp (qd s hs)
    have cone : clockFactor i*ε*(T-s) ≤ J s-G y ∧ J s-G y ≤ fastFactor i*ε*(T-s) :=
      h.cone s hs y
    constructor <;> apply le_of_mul_le_mul_right _ (sub_pos.mpr hs.2) <;>
      linarith only [cone.1,cone.2,close.1,close.2]
  have lim : Tendsto (fun s => B*(T-s)) (𝓝[<] T) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    simpa only [sub_self,mul_zero] using (ht.const_sub T).const_mul B
  have lo : clockFactor i*ε ≤ -d := by
    simpa only [sub_zero] using le_of_tendsto (lim.const_sub (clockFactor i*ε))
      (eventually_of_mem (Ico_mem_nhdsLT hT) fun s hs => (bounds s hs).1)
  have hi : -d ≤ fastFactor i*ε := by
    simpa only [add_zero] using ge_of_tendsto (lim.const_add (fastFactor i*ε))
      (eventually_of_mem (Ico_mem_nhdsLT hT) fun s hs => (bounds s hs).2)
  exact ⟨hdiff,hlim,neg_pos.mp ((mul_pos (clockFactor_pos i) he).trans_le lo),lo,hi,qd⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
