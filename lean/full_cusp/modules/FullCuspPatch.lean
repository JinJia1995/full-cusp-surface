import FullCuspBoundary

/-!
# Crossing the regular part of the roof

One local physical solution on a ball suffices at each regular point.
The ball can depend on the point. We first shrink it so that the new
values stay in a preassigned compact neighborhood of the old range.
We then repeat the ball over the transverse lattice. The comparison
class requires this periodicity even if the local solution was obtained
by an arbitrary choice of data outside a smaller ball.
-/

namespace Cusp.FullBoundary

open Set Filter Cartesian FullAtlas
open scoped Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Problem n E} {K W : Set E} {T : Y n → ℝ} {u : Space n → E} {p : Space n}

/-- Choose the enlarged compact range before choosing a propagation speed. -/
theorem state_buffer [FiniteDimensional ℝ E] {Ω : Set E} (cp : IsCompact K)
    (op : IsOpen Ω) (safe : K ⊆ Ω) :
    ∃ W : Set E, IsCompact W ∧ W ⊆ Ω ∧ K ⊆ interior W := by
  letI := FiniteDimensional.proper ℝ E
  obtain ⟨δ,hδ,sub⟩ := cp.exists_cthickening_subset_open op safe
  refine ⟨Metric.cthickening δ K,cp.cthickening,sub,?_⟩
  exact (Metric.self_subset_thickening hδ K).trans
    (Metric.thickening_subset_interior_cthickening δ K)

/-- The equation and equality on the incoming side are local. No restriction
on the range or on the periods of the new solution is imposed here. -/
def Overshoot (Q : Problem n E) (T : Y n → ℝ) (u : Space n → E) (p : Space n) : Prop :=
  ∃ r > (0 : ℝ), ∃ v : Space n → E, ∀ q ∈ Metric.ball p r,
    ContDiffAt ℝ 1 v q ∧ equation Q.A Q.D v q ∧ (q ∈ below T → v q = u q)

theorem Overshoot.shrink (h : Overshoot Q T u p) (hp : p ∈ roof T)
    (ht : 0 < time n p) (cp : IsCompact K) (safe : MapsTo u (below T) K)
    (buffer : K ⊆ interior W) :
    ∃ S ∈ 𝓝 p, IsOpen S ∧ ∃ v : Space n → E, ∀ q ∈ S,
      v q ∈ W ∧ ContDiffAt ℝ 1 v q ∧ equation Q.A Q.D v q ∧
      (q ∈ below T → v q = u q) := by
  obtain ⟨r,hr,v,sol⟩ := h
  have atp := (sol p (Metric.mem_ball_self hr)).1.continuousAt
  have path : Tendsto (vertical p) (𝓝[<] (time n p)) (𝓝 p) := by
    simpa only [vertical_self] using
      ((continuous_vertical p).continuousAt (x := time n p)).continuousWithinAt
        (s := Iio (time n p)) |>.tendsto
  have top : v p ∈ K := by
    apply cp.isClosed.mem_of_tendsto (atp.tendsto.comp path)
    filter_upwards [path.eventually (Metric.ball_mem_nhds p hr), Ioo_mem_nhdsLT ht] with s hb hs
    have live : vertical p s ∈ below T := by
      simp only [below,mem_setOf_eq,time_vertical,vertical,transverse_event,time_event]
      exact ⟨hs.1.le,hs.2.trans_eq hp⟩
    rw [Function.comp_apply,(sol _ hb).2.2 live]
    exact safe live
  have near := atp (isOpen_interior.mem_nhds (buffer top))
  obtain ⟨O,sub,op,here⟩ := mem_nhds_iff.mp (inter_mem (Metric.ball_mem_nhds p hr) near)
  exact ⟨O,op.mem_nhds here,op,v,fun q hq =>
    ⟨interior_subset (sub hq).2,sol q (sub hq).1⟩⟩

namespace Repeat

def shift (period : Fin n → ℝ) (k : Fin n → ℤ) : Space n :=
  ∑ j, k j • (period j • e (some j.succ))

variable {period : Fin n → ℝ}

theorem single (i : Fin n) :
    shift period (Pi.single i 1) = period i • e (some i.succ) := by
  simp [shift,Pi.single_apply]

theorem add (k l : Fin n → ℤ) :
    shift period (k+l) = shift period k + shift period l := by
  simp only [shift,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem sub (k l : Fin n → ℤ) :
    shift period (k-l) = shift period k - shift period l := by
  simp only [shift,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

theorem coord (k : Fin n → ℤ) (i : Fin n) :
    shift period k (some i.succ) = (k i : ℝ) * period i := by
  simp [shift,Finset.sum_apply,Cartesian.e,Pi.single_apply,mul_comm]

def cell (period : Fin n → ℝ) (p : Space n) : Set (Space n) :=
  {q | ∀ i : Fin n, |q (some i.succ)-p (some i.succ)| < period i/2}

theorem open_cell (period : Fin n → ℝ) (p : Space n) : IsOpen (cell period p) := by
  simp only [cell,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    (((continuous_apply _).sub continuous_const).abs) continuous_const

theorem unique (pos : ∀ i, 0 < period i) {q : Space n} {k l : Fin n → ℤ}
    (a : q + shift period k ∈ cell period p) (b : q + shift period l ∈ cell period p) :
    k = l := by
  funext i
  have ha := abs_lt.mp (a i)
  have hb := abs_lt.mp (b i)
  simp only [Pi.add_apply,coord] at ha hb
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · have hh : (k i : ℝ) + 1 ≤ l i := by exact_mod_cast Int.add_one_le_of_lt h
    linarith only [ha.1,hb.2,mul_le_mul_of_nonneg_right hh (pos i).le]
  · have hh : (l i : ℝ) + 1 ≤ k i := by exact_mod_cast Int.add_one_le_of_lt h
    linarith only [hb.1,ha.2,mul_le_mul_of_nonneg_right hh (pos i).le]

theorem periodic {Z : Type} {v : Space n → Z}
    (h : ∀ i, Function.Periodic v (period i • e (some i.succ))) (k : Fin n → ℤ) :
    Function.Periodic v (shift period k) := by
  unfold shift
  refine Finset.sum_induction _ (Function.Periodic v) (fun _ _ a b => a.add_period b) ?_ ?_
  · exact fun q => by simp
  · intro i _
    exact (h i).zsmul _

theorem transport (d : Development Q) (k : Fin n → ℤ) {q : Space n} (hq : q ∈ d.dom) :
    q + shift Q.period k ∈ d.dom ∧ d.sol (q + shift Q.period k) = d.sol q := by
  classical
  let v := fun z => if z ∈ d.dom then some (d.sol z) else none
  have h (i : Fin n) : Function.Periodic v (Q.period i • e (some i.succ)) := by
    intro z
    by_cases hz : z ∈ d.dom
    · simp only [v,if_pos hz,if_pos ((d.periodic i z).mpr hz),d.shift i z hz]
    · simp only [v,if_neg hz,if_neg (mt (d.periodic i z).mp hz)]
  have eq := periodic h k q
  simp only [v,if_pos hq] at eq
  split at eq
  · exact ⟨by assumption,Option.some.inj eq⟩
  · contradiction

end Repeat

/-- Translation preserves the full physical equation. This only requires
the first derivative of the comparison field on the original ball. -/
theorem translate_equation {w q : Space n} {v g : Space n → E}
    (eq : g =ᶠ[𝓝 q] fun z => v (z+w))
    (reg : ContDiffAt ℝ 1 v (q+w)) (sol : equation Q.A Q.D v (q+w)) :
    ContDiffAt ℝ 1 g q ∧ equation Q.A Q.D g q := by
  have tr : HasFDerivAt (fun z : Space n => z+w) (ContinuousLinearMap.id ℝ _) q :=
    (hasFDerivAt_id q).add_const w
  have diff : fderiv ℝ g q = fderiv ℝ v (q+w) := by
    rw [eq.fderiv_eq]
    exact ((reg.differentiableAt le_rfl).hasFDerivAt.comp q tr).fderiv
  refine ⟨(reg.comp q (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq eq,?_⟩
  rw [equation,diff,eq.eq_of_nhds]
  exact sol

/-- Extend the local field to the union of all translates of a smaller
ball. Distinct copies are disjoint by the strict half-period condition. -/
theorem repeat_patch (d : Development Q) (hp : ∀ i, 0 < Q.period i)
    {S : Set (Space n)} (op : IsOpen S) (here : p ∈ S)
    {v : Space n → E} (sol : ∀ q ∈ S, v q ∈ Q.Ω ∧ ContDiffAt ℝ 1 v q ∧
      equation Q.A Q.D v q ∧ (q ∈ d.dom → v q = d.sol q)) :
    Nonempty (Patch d p) := by
  classical
  let V := S ∩ Repeat.cell Q.period p
  have small : IsOpen V := op.inter (Repeat.open_cell _ _)
  let τ := Repeat.shift Q.period
  let O := {q : Space n | ∃ k, q + τ k ∈ V}
  let u := fun q => if h : q ∈ O then v (q + τ (Classical.choose h)) else 0
  have at_copy (q : Space n) (k : Fin n → ℤ) (h : q + τ k ∈ V) :
      u q = v (q + τ k) := by
    have live : q ∈ O := ⟨k,h⟩
    have he : Classical.choose live = k := Repeat.unique hp (Classical.choose_spec live).2 h.2
    simp only [u,dif_pos live,he]
  have local_eq (q : Space n) (k : Fin n → ℤ) (h : q + τ k ∈ V) :
      u =ᶠ[𝓝 q] fun z => v (z + τ k) := by
    have c : Continuous (fun z : Space n => z + τ k) := continuous_id.add continuous_const
    exact eventually_of_mem (c.continuousAt (small.mem_nhds h)) fun z hz => at_copy z k hz
  have move (i : Fin n) (q : Space n) (k : Fin n → ℤ) :
      (q + Q.period i • e (some i.succ)) + τ (k-Pi.single i 1) = q + τ k := by
    rw [show τ _ = _ from Repeat.sub k (Pi.single i 1),Repeat.single]
    exact add_add_sub_cancel _ _ _
  have ok (q : Space n) (h : q ∈ O) : ContDiffAt ℝ 1 u q ∧ equation Q.A Q.D u q := by
    obtain ⟨k,hk⟩ := h
    have hq := sol _ hk.1
    exact translate_equation (Q := Q) (local_eq q k hk) hq.2.1 hq.2.2.1
  refine ⟨⟨O,?_,?_,u,?_,?_,?_,fun q h => (ok q h).1,fun q h => (ok q h).2,?_⟩⟩
  · rw [isOpen_iff_mem_nhds]
    rintro q ⟨k,hk⟩
    have c : Continuous (fun z : Space n => z + τ k) := continuous_id.add continuous_const
    exact mem_of_superset (c.continuousAt (small.mem_nhds hk)) (fun _ h => ⟨k,h⟩)
  · refine ⟨0,?_⟩
    have z : τ 0 = 0 := by simp [τ,Repeat.shift]
    rw [z,add_zero]
    exact ⟨here,fun i => by simpa using half_pos (hp i)⟩
  · intro i q
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨k+Pi.single i 1,?_⟩
      rw [← move i,add_sub_cancel_right]
      exact hk
    · rintro ⟨k,hk⟩
      exact ⟨k-Pi.single i 1,by rwa [move]⟩
  · rintro i q ⟨k,hk⟩
    rw [at_copy q k hk,at_copy _ (k-Pi.single i 1) (by rwa [move]),move]
  · rintro q ⟨k,hk⟩
    rw [at_copy q k hk]
    exact (sol _ hk.1).1
  · rintro q ⟨⟨k,hk⟩,hq⟩
    obtain ⟨inside,val⟩ := Repeat.transport d k hq
    exact (at_copy q k hk).trans (((sol _ hk.1).2.2.2 inside).trans val)

theorem Overshoot.patch (h : Overshoot Q T u p) (pos : ∀ i, 0 < Q.period i)
    (hp : p ∈ roof T) (ht : 0 < time n p) (cp : IsCompact K)
    (safe : MapsTo u (below T) K) (buffer : K ⊆ interior W)
    {ν : ℝ} (d : Development (fixedCone Q W ν)) (hd : d.dom = below T) (hu : d.sol = u) :
    Nonempty (Patch d p) := by
  obtain ⟨S,near,op,v,sol⟩ := h.shrink hp ht cp safe buffer
  apply repeat_patch d pos op (mem_of_mem_nhds near) (v := v)
  rw [hu,hd]
  exact sol

section Incoming

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Problem n V} {M : V → LocalEnergy.Form V} {K W : Set V} {ν : ℝ}

/-- The propagation speed is chosen on W. All incoming values lie in
the smaller compact set K. Each local overshoot can therefore be used
in the very same comparison class, after shrinking its own ball. -/
theorem sharp_boundary (sys : Branch.Symmetric P.A P.D M P.Ω) (cp : IsCompact W)
    (safe : W ⊆ P.Ω) (hn : 1 ≤ ν) (speed : SpeedBound P M W ν)
    (hp : ∀ i, 0 < P.period i) (compact : IsCompact K) (buffer : K ⊆ interior W)
    {T : Y n → ℝ} {u : Space n → V}
    (classicalSol : Overlap.Classical P.A P.D K T u)
    (base : ∀ p, time n p = 0 → u p = P.g p)
    (topPeriod : ∀ i : Fin n, Function.Periodic T (P.period i • (Pi.single i 1 : Y n)))
    (fieldPeriod : ∀ i : Fin n, ∀ p ∈ below T, u (p + P.period i • e (some i.succ)) = u p)
    (pos : ∀ y, 0 < T y) {L : ℝ} (hL : 0 ≤ L) (small : L*ν < 1)
    (slope : ∀ y z, T y - T z ≤ L*dist y z) (g : Chart u T)
    (overshoot : ∀ x y, x ≠ g.location y → Overshoot P T u (event (T y) x y)) :
    ∃ d : Development (fixedCone P W ν), Greatest d ∧ d.dom = unionDom (fixedCone P W ν) ∧
      below T ⊆ d.dom ∧ EqOn d.sol u (below T) ∧ frontier d.dom ∩ roof T = range g.contact := by
  have wide : Overlap.Classical P.A P.D W T u :=
    ⟨classicalSol.top,fun _ h => interior_subset (buffer (classicalSol.safe h)),
      classicalSol.smooth,classicalSol.pde⟩
  let d := incoming P W hn wide base topPeriod fieldPeriod pos hL small slope
  have regular (x : ℝ) (y : Y n) (hx : x ≠ g.location y) :
      Nonempty (Patch d (event (T y) x y)) :=
    (overshoot x y hx).patch hp (by simp [roof]) (by simpa only [time_event] using pos y)
      compact classicalSol.safe buffer d rfl rfl
  obtain ⟨f,hf,eq,exact_boundary⟩ :=
    fixed_local_boundary sys cp safe hn speed d pos rfl small (lift_slope hL slope) g regular
  exact ⟨f,hf,eq,(hf d).1,(hf d).2,exact_boundary⟩

end Incoming
end
end Cusp.FullBoundary

#print axioms Cusp.FullBoundary.state_buffer
#print axioms Cusp.FullBoundary.Overshoot.shrink
#print axioms Cusp.FullBoundary.repeat_patch
#print axioms Cusp.FullBoundary.Overshoot.patch
#print axioms Cusp.FullBoundary.sharp_boundary
