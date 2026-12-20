import RightTrace
import ClassicalLifespan

/-!
# One-sided classical solutions

A continuous choice of the derivative on the forward strip gives
C¹ regularity there. It also supplies the local gradient bound in
the comparison theorem. No separate derivative estimate is required
of a competing C¹ solution up to the initial slice.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory SimpleWave Chain Strip
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {period : Fin n → ℝ} {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {Ω : Set E} {T S : ℝ} {U V : Space n → E}

theorem RightRegular.contDiff (reg : RightRegular A D T U) :
    ContDiffOn ℝ 1 U {x | time n x ∈ Ico 0 T} := by
  obtain ⟨J,cont,jet⟩ := reg
  rw [← zero_add (1 : WithTop ℕ∞),contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro x hx
  exact ⟨_,by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin,by simp,
    J,fun y hy => (jet y hy).1,contDiffOn_zero.mpr cont⟩

theorem RightRegular.flow (reg : RightRegular A D T U)
    (per : ∀ i, Function.Periodic U (period i • e (some i.succ)))
    (states : ∀ b ∈ Ico 0 T, ∃ H : Set E, IsCompact H ∧ H ⊆ Ω ∧
      ∀ x, time n x ∈ Icc 0 b → U x ∈ H) :
    ClassicalFlow period A D Ω T U := by
  have smooth := reg.contDiff
  obtain ⟨J,cont,jet⟩ := reg
  let W := {x | time n x ∈ Ico 0 T}
  have near (x) (h : time n x ∈ Ioo 0 T) : W ∈ 𝓝 x :=
    ((time n).continuous.tendsto x).eventually
      (mem_of_superset (Ioo_mem_nhds h.1 h.2) Ioo_subset_Ico_self)
  have deriv (x) (h : time n x ∈ Ioo 0 T) : fderiv ℝ U x = J x :=
    ((jet x (Ioo_subset_Ico_self h)).1.hasFDerivAt (near x h)).fderiv
  intro b hb
  obtain ⟨H,compact,safe,stay⟩ := states b hb
  have inside {x : Space n} (h : time n x ∈ Ioc 0 b) : time n x ∈ Ioo 0 T :=
    ⟨h.1,h.2.trans_lt hb.2⟩
  refine ⟨H,compact,safe,per,stay,smooth.continuousOn.mono ?_,?_,?_⟩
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

theorem ClassicalLifespan.compare (life : ClassicalLifespan period A D Ω T U)
    (pos : 0 < S) (reg : RightRegular A D S V)
    (per : ∀ i, Function.Periodic V (period i • e (some i.succ)))
    (states : ∀ b ∈ Ico 0 S, ∃ H : Set E, IsCompact H ∧ H ⊆ Ω ∧
      ∀ x, time n x ∈ Icc 0 b → V x ∈ H)
    (same : ∀ᵐ z ∂volume, U (spatial n z) = V (spatial n z)) :
    S ≤ T ∧ ∀ x, time n x ∈ Ico 0 S → U x = V x :=
  life.2.2 S pos V (reg.flow per states) same

end Cusp.Cartesian
