import FullCuspIntrinsic
import FullCuspPastTrans
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Backward germs and nonempty sections of a compact causal past

A velocity in the convex hull determines a local autonomous field by
keeping its mixture of Rayleigh directions fixed. Picard--Lindelöf
produces a genuine curve through the prescribed endpoint. This is used
only at positive times, where the solution is differentiable on an open
set. The time component of every velocity is one.
-/

namespace Cusp.FullBoundary
open Set Filter Cartesian FullAtlas MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Problem n E} {M : E → LocalEnergy.Form E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem flow_past {v : Space n → Space n} {u : Space n → E}
    {B : E → Set (Space n)} {p : Space n}
    (ht : 0 < time n p) (hv : ContDiffAt ℝ 1 v p)
    (valid : ∀ᶠ q in 𝓝 p, v q ∈ B (u q) ∧ time n (v q) = 1) :
    ∃ γ : ℝ → Space n, γ 0 = p ∧ HasDerivAt γ (-(v p)) 0 ∧
      ∀ᶠ r in 𝓝[>] 0, γ r ∈ past B u p ∧ time n (γ r) = time n p - r := by
  let b := time n p
  obtain ⟨f,base,ε,hε,ode⟩ := exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt b hv
  have start : HasDerivAt f (v p) b := by
    simpa only [base] using ode b ⟨sub_lt_self _ hε,lt_add_of_pos_right _ hε⟩
  have near : ∀ᶠ t in 𝓝 b, HasDerivAt f (v (f t)) t ∧
      ContinuousAt v (f t) ∧ v (f t) ∈ B (u (f t)) ∧ time n (v (f t)) = 1 := by
    have h : Tendsto f (𝓝 b) (𝓝 p) := by simpa only [base] using start.continuousAt.tendsto
    filter_upwards [Ioo_mem_nhds (sub_lt_self b hε) (lt_add_of_pos_right _ hε),
      h.eventually (hv.eventually (by simp)),h.eventually valid] with t ho reg legal
    exact ⟨ode _ ho,reg.continuousAt,legal⟩
  obtain ⟨δ,hδ,all⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp near
  let I := Icc (b-δ) b
  have onI {t : ℝ} (ht : t ∈ I) : t ∈ Metric.closedBall b δ := by
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have diff (t) (h : t ∈ I) := (all (onI h)).1
  have clock (t) (h : t ∈ I) : time n (f t) = t := by
    have deriv : ∀ x ∈ uIcc t b, HasDerivAt (fun s => time n (f s)) 1 x := by
      rw [uIcc_of_le h.2]
      intro x hx
      have hx' : x ∈ I := ⟨h.1.trans hx.1,hx.2⟩
      rw [← (all (onI hx')).2.2.2]
      exact (time n).hasFDerivAt.comp_hasDerivAt x (diff _ hx')
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (1:ℝ)) deriv
      intervalIntegrable_const
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_one,base] at eq
    exact (sub_right_inj (a := b)).mp eq.symm
  refine ⟨fun r => f (b-r),by simpa using base,?_,?_⟩
  · have hr := start.scomp_of_eq (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_sub b) (by simp)
    simpa using hr
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r hr hrt hrb
  have h₀ : 0 < r := hr
  have mem : b-r ∈ I := ⟨sub_le_sub_left (le_of_lt hrt) _,sub_le_self _ h₀.le⟩
  have incl : Icc (b-r) b ⊆ I := Icc_subset_Icc mem.1 le_rfl
  have cont : ContinuousOn f (Icc (b-r) b) :=
    fun _ h => (diff _ (incl h)).continuousAt.continuousWithinAt
  refine ⟨Or.inr ⟨f,b-r,sub_nonneg.mpr (le_of_lt hrb),sub_lt_self _ h₀,rfl,base,
    clock _ mem,cont,cont.mono Ioc_subset_Icc_self,?_,?_,?_⟩,clock _ mem⟩
  · exact fun t h => clock t (incl (Ioc_subset_Icc_self h))
  · intro a s ha has hs
    have sub : uIcc a s ⊆ I := by
      rw [uIcc_of_le has]
      exact (Icc_subset_Icc ha.le hs).trans incl
    have c : ContinuousOn (deriv f) (uIcc a s) := by
      have c' : ContinuousOn (v ∘ f) (uIcc a s) :=
        fun _ h => ((all (onI (sub h))).2.1.comp (diff _ (sub h)).continuousAt).continuousWithinAt
      exact c'.congr fun _ h => (diff _ (sub h)).deriv
    have int : IntervalIntegrable (deriv f) volume a s := c.intervalIntegrable
    exact ⟨int,(intervalIntegral.integral_deriv_eq_sub
      (fun _ h => (diff _ (sub h)).differentiableAt) int).symm⟩
  · apply Eventually.of_forall
    intro t h
    have hu := incl (Ioo_subset_Icc_self h)
    rw [(diff _ hu).deriv]
    exact (all (onI hu)).2.2.1

theorem past_germ (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (intrinsic : ∀ v ∈ Q.Ω, Q.B v = propagation Q M v)
    (d : Development Q) (p : Space n) (hp : p ∈ d.dom) (ht : 0 < time n p)
    (v : Space n) (hv : v ∈ Q.B (d.sol p)) :
    ∃ γ : ℝ → Space n, γ 0 = p ∧ HasDerivAt γ (-v) 0 ∧
      ∀ᶠ r in 𝓝[>] 0, γ r ∈ past Q.B d.sol p ∧ time n (γ r) = time n p - r := by
  rw [intrinsic _ (d.safe hp)] at hv
  obtain ⟨F,eq,valid,smooth,_⟩ := frozen_velocity sys (K := ∅) (L := 0)
    (fun _ h => False.elim h) hv
  have deriv := (smooth _ (d.safe hp)).comp p ((d.smooth _ hp).contDiffAt (world_nhds ht))
  have legal : ∀ᶠ q in 𝓝 p, (F ∘ d.sol) q ∈ Q.B (d.sol q) ∧
      time n ((F ∘ d.sol) q) = 1 := by
    filter_upwards [d.nhds_of_pos hp ht] with q hq
    rw [intrinsic _ (d.safe hq)]
    exact ⟨valid _,propagation_time (valid _)⟩
  simpa only [Function.comp_apply,eq] using flow_past ht deriv legal


theorem past_slice [Nontrivial E] [FiniteDimensional ℝ E]
    (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (intrinsic : ∀ v ∈ Q.Ω, Q.B v = propagation Q M v)
    (d : Development Q) (p : Space n) (hp : p ∈ d.dom)
    (cp : IsCompact (past Q.B d.sol p)) (s : ℝ) (hs : s ∈ Icc 0 (time n p)) :
    ∃ q ∈ past Q.B d.sol p, time n q = s := by
  let K := past Q.B d.sol p ∩ {q | s ≤ time n q}
  have compact : IsCompact K :=
    cp.inter_right (isClosed_le continuous_const (time n).continuous)
  obtain ⟨q,⟨hq,low⟩,first⟩ := compact.exists_isMinOn
    ⟨p,self_past _ _ _,hs.2⟩ (time n).continuous.continuousOn
  change s ≤ time n q at low
  refine ⟨q,hq,?_⟩
  by_contra ne
  have lt := low.lt_of_ne (Ne.symm ne)
  have hq' := d.contains_past hp hq
  obtain ⟨z,hz⟩ := exists_ne (0:E)
  have wr : ray Q M (d.sol q) z ∈ Q.B (d.sol q) :=
    ray_mem M _ (intrinsic _ (d.safe hq')).ge hz
  obtain ⟨γ,_,_,ev⟩ := past_germ sys intrinsic d q hq' (hs.1.trans_lt lt) _ wr
  obtain ⟨L,_,bound,_⟩ := (intrinsic_regular sys intrinsic).region d _ cp (d.contains_past hp)
  obtain ⟨r,⟨hr,ht⟩,hγ,eq⟩ :=
    (Eventually.and (Ioo_mem_nhdsGT (sub_pos.mpr lt)) ev).exists
  have mem : γ r ∈ K := ⟨past_trans bound hγ hq,
    show s ≤ time n (γ r) from by linarith⟩
  exact (not_lt_of_ge (show time n q ≤ time n (γ r) from first mem)) (by rw [eq];exact sub_lt_self _ hr)

end
end Cusp.FullBoundary

#print axioms Cusp.FullBoundary.past_germ
#print axioms Cusp.FullBoundary.past_slice
