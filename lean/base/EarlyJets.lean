import EarlyUniform
import SmoothResult

/-!
# Spatial derivative bounds on the first cylinder

Inside the longitudinal interval of the cell we reduce each transverse
coordinate modulo its period. Both fields and every spatial derivative
have the same value at the resulting representative. Outside the region
reached by the perturbation, finite propagation identifies the germs of
the two solutions, including on the first and last time slices.
-/
namespace Cusp.Reg
open Set Filter Chain Normal SimpleWave Strip StripNorm Weights
open scoped Topology

variable {D : Type*} {ι κ E : Type} [Fintype ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {ν P D₀ η : ℝ}
  {f g U V : D → E}

set_option maxHeartbeats 1300000 in
theorem Geometry.periodic_cell (geo : Geometry ax pre b A ν)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    (pu : ∀ i, Function.Periodic U (ax.period i))
    (pv : ∀ i, Function.Periodic V (ax.period i))
    (x : D) (hx : l x ∈ Icc (pre.lo ax.k) (pre.up ax.k)) :
    ∃ z : Icc pre.lo pre.up, ∃ Δ, x = Axes.origin e t (θ x) + ax.L z.val + Δ ∧
      Function.Periodic U Δ ∧ Function.Periodic V Δ := by
  obtain ⟨w,eq⟩ := geo.span x
  let m := fun i => ⌊(w i - pre.lo i)/(pre.up i - pre.lo i)⌋
  let d : Point n := fun i => if i = ax.k then 0 else (m i : ℝ)*(pre.up i - pre.lo i)
  have dk : d ax.k = 0 := if_pos rfl
  have label : l x = w ax.k := by
    rw [eq]
    simp [Axes.origin,ax.fixed,ax.read]
  have bounds (i) : pre.lo i ≤ (w-d) i ∧ (w-d) i ≤ pre.up i := by
    by_cases hi : i = ax.k
    · subst i
      rw [Pi.sub_apply,dk,sub_zero,← label]
      exact hx
    · have h := sub_pos.mpr (pre.chart.widths i)
      have lower : (m i : ℝ)*(pre.up i - pre.lo i) ≤ w i - pre.lo i :=
        (le_div_iff₀ h).mp (Int.floor_le _)
      have upper : w i - pre.lo i < ((m i : ℝ)+1)*(pre.up i - pre.lo i) :=
        (div_lt_iff₀ h).mp (Int.lt_floor_add_one _)
      simp only [Pi.sub_apply,d,if_neg hi]
      constructor <;> linarith only [lower,upper]
  have shift (F : D → E) (per : ∀ i, Function.Periodic F (ax.period i)) :
      Function.Periodic F (ax.L d) := by
    have sum : (∑ i, d i • (Pi.single i 1 : Point n)) = d := by
      simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using Finset.univ_sum_single d
    rw [← sum,map_sum]
    refine Finset.sum_induction _ (Function.Periodic F) (fun _ _ p q => p.add_period q) ?_ ?_
    · intro z
      rw [add_zero]
    · intro i _
      rw [map_smul]
      rcases ax.full i with hi | ⟨j,hj⟩
      · subst i
        rw [dk,zero_smul]
        intro z
        rw [add_zero]
      · subst i
        rw [show d (ax.j j) = (m (ax.j j) : ℝ)*(pre.up (ax.j j)-pre.lo (ax.j j)) from
          if_neg (ax.distinct j),widths _ (ax.distinct j),mul_smul,Int.cast_smul_eq_zsmul]
        exact (per j).zsmul _
  refine ⟨⟨w-d,fun i => (bounds i).1,fun i => (bounds i).2⟩,ax.L d,?_,shift U pu,shift V pv⟩
  change x = Axes.origin e t (θ x) + ax.L (w-d) + ax.L d
  rw [map_sub,add_assoc,sub_add_cancel]
  exact eq

variable [DecidableEq κ] [Fintype κ]

theorem Geometry.early_exterior (geo : Geometry ax pre b A ν)
    (href : Segment ax pre g pre.stop V)
    (outside : ∀ x, θ x = 0 → D₀ ≤ |l x-P| → f x = g x)
    (seg : Segment ax pre f pre.stop U) (v : ℝ) (hv : v ∈ Icc 0 pre.stop)
    (z : ℝ × Icc lo up) (far : D₀ + ν*pre.stop < |z.1-P|) :
    U =ᶠ[𝓝 (ax.cylinder v z)] V := by
  obtain ⟨u,hu,us⟩ := seg.padded
  obtain ⟨w,hw,ws⟩ := href.padded
  have pad := lt_min hu hw
  have initial : (0 : ℝ) ∈ Ioo (-(min u w)) (pre.stop + min u w) :=
    ⟨neg_neg_of_pos pad,add_pos_of_nonneg_of_pos (hv.1.trans hv.2) pad⟩
  apply geo.outside
    (us.restrict (Icc_subset_Icc (neg_le_neg (min_le_left u w))
      (add_le_add le_rfl (min_le_left u w))))
    (ws.restrict (Icc_subset_Icc (neg_le_neg (min_le_right u w))
      (add_le_add le_rfl (min_le_right u w)))) initial
    (fun x hx gap => (seg.trace x hx).trans ((outside x hx gap).trans (href.trace x hx).symm))
  · rw [(ax.cylinder_coord v z).1]
    exact ⟨initial.1.trans_le hv.1,hv.2.trans_lt (lt_add_of_pos_right _ pad)⟩
  · rw [(ax.cylinder_coord v z).1,(ax.cylinder_coord v z).2,sub_zero,abs_of_nonneg hv.1]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 geo.nonneg)).trans_lt far

theorem Geometry.early_jets [CompleteSpace E] (geo : Geometry ax pre b A ν)
    (href : Segment ax pre g pre.stop V)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    (left : pre.lo ax.k < P-(D₀+ν*pre.stop)) (right : P+(D₀+ν*pre.stop) < pre.up ax.k)
    (hN : 2*sob (n+1)+1 + sob (n+1) ≤ N) (hη : 0 < η) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {f U : D → E},
      (∀ x, θ x = 0 → D₀ ≤ |l x-P| → f x = g x) → Segment ax pre f pre.stop U →
      EarlyControl ax pre U V η → ∀ v ∈ Icc 0 pre.stop, ∀ z : ℝ × Icc lo up,
      ∀ α ∈ Cell.spatialWords t (2*sob (n+1)+2),
        ‖mixed e α U (ax.cylinder v z) - mixed e α V (ax.cylinder v z)‖ ≤ M := by
  obtain ⟨B,hB,embed⟩ := low_uniform (E := E) pre.chart.widths ax.L e t pre.dir
    pre.sys.spatial pre.chart.normal hN
  have pos := mul_nonneg hB hη.le
  refine ⟨B*η,pos,?_⟩
  intro f U outside seg early v hv z α hα
  rcases lt_or_ge (D₀+ν*pre.stop) |z.1-P| with far | near
  · have germ := geo.early_exterior href outside seg v hv z far
    rw [(Germ.mixed_eventuallyEq e α germ).eq_of_nhds,sub_self,norm_zero]
    exact pos
  have loc : l (ax.cylinder v z) ∈ Icc (pre.lo ax.k) (pre.up ax.k) := by
    rw [(ax.cylinder_coord v z).2]
    obtain ⟨hl,hr⟩ := abs_le.mp near
    constructor <;> linarith only [hl,hr,left,right]
  obtain ⟨u,Δ,eq,pu,pv⟩ := geo.periodic_cell widths seg.tube.per href.tube.per _ loc
  rw [(ax.cylinder_coord v z).1] at eq
  rw [eq,level_periodic_word pu,level_periodic_word pv]
  obtain ⟨len,space⟩ := Cell.mem_spatialWords.mp hα
  have rt := (Real.sqrt_le_sqrt (early v hv).2).trans_eq (Real.sqrt_sq hη.le)
  exact (embed (Axes.origin e t v) U V seg.tube.smooth href.tube.smooth α len space u).trans
    (mul_le_mul_of_nonneg_left rt hB)

end Cusp.Reg
