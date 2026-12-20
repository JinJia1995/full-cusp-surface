import FullCuspMollify
import FullCuspLocalize
import FullCuspRestart

/-!
# A local solution from a regular incoming germ

First extend the germ, then choose the restart lifetime using a
single bound for all approximating fields and all nearby initial
slices. The initial time can now approach the point without shrinking
the neighborhood on which the solutions exist.
-/
namespace Cusp.FullRestart
open Set Filter Cartesian FullClock StripNorm Branch
open scoped ContDiff Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {Q : E → LocalEnergy.Form E} {Ω : Set E}

theorem local_start (sys : Symmetric A D Q Ω)
    {V : Space 2 → E} {p : Space 2}
    (smooth : ContDiffAt ℝ 10 V p) (inside : V p ∈ Ω) :
    ∃ r > 0, ∀ s ∈ Ioo (time 2 p-r) (time 2 p), ∃ v : Space 2 → E,
      ∀ q ∈ Metric.ball p r, v q ∈ Ω ∧ ContDiffAt ℝ 1 v q ∧
        equation A D v q ∧ (time 2 q = s → v q = V q) := by
  obtain ⟨W,d,ρ,hd,hρ,ball,agree,cw,per,ran,tail⟩ := localize sys.domain inside smooth
  obtain ⟨a,ha,near⟩ := Metric.eventually_nhds_iff.mp agree
  let P := fun _ : Fin 2 => 2*Real.pi
  have hp (j : Fin 2) : 0 < P j := mul_pos two_pos Real.pi_pos
  have periodic (j) : Function.Periodic W ((axes one_pos P hp).period j) := by
    rw [axes_period]
    exact per j
  obtain ⟨C,hC,g,sg,pg,bound,limit⟩ := Cusp.FullRestart.mollify one_pos P hp (V p) W cw
    periodic hd hρ ran tail (time 2 p)
  obtain ⟨b,hb,J,_,sub,ok⟩ := native_restart one_pos P hp A D Q sys sys.domain
    (Subset.refl Ω) (isCompact_closedBall _ _) ball (fun _ => V p) contDiff_const
    ⟨0,fun _ _ _ => rfl⟩ C hC.le
  let r := min 1 (min a (b/2))
  have hr : 0 < r := lt_min one_pos (lt_min ha (half_pos hb))
  have r₁ : r ≤ 1 := min_le_left _ _
  have ra : r ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have rb : r ≤ b/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,?_⟩
  intro s hs
  have hs' : s ∈ Icc (time 2 p-1) (time 2 p+1) :=
    ⟨by linarith only [r₁,hs.1],by linarith only [hs.2]⟩
  obtain ⟨v,sol,tr,_⟩ := ok s g sg pg (fun i => bound i s hs')
  refine ⟨v,?_⟩
  intro q hq
  have gap : |time 2 q - time 2 p| < r := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist q p none).trans_lt hq
  obtain ⟨left,right⟩ := abs_lt.mp gap
  have t : time 2 q ∈ Ioo (s-b) (s+b) :=
    ⟨by linarith only [left,rb,hs.2,hb],by linarith only [right,rb,hs.1]⟩
  obtain ⟨inJ,c,eq⟩ := sol q t
  exact ⟨sub inJ,c,eq,fun h => (tr q h _ (limit q)).trans
    (near ((Metric.mem_ball.mp hq).trans_le ra))⟩

end
end Cusp.FullRestart

#print axioms Cusp.FullRestart.local_start
