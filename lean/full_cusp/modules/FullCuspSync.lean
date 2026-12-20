import FullCuspMatches

/-!
# Agreement at the entrance and the equations below the cuts

At an entrance time strictly below the plane shock the plane positions
at the center and the two edges are strictly ordered. This strict order
persists for positions taken from *different* clocks. Thus the comparison
of physical fields identifies the local branches used in all charts.
-/
namespace Cusp.FullClock
open Set Filter Cartesian SimpleWave Strip StripNorm Branch FullCurrent FullBoundary FullAtlas
open scoped Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ δ α β : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

def SyncSize (g : Setup A D B Ω f w x₀ ℓ) (τ α β : ℝ) : Prop :=
  ∀ d e : ℝ, |d| ≤ 10*β → |e| ≤ 10*β →
    let x := g.ref.track (baseTime w x₀ τ/(1+d)) 0
    let Y := g.ref.track (baseTime w x₀ τ/(1+e))
    Y (-g.win.r) + 2*(α*(g.ref.c/100)) < x ∧ x + 2*(α*(g.ref.c/100)) < Y g.win.r

theorem Setup.sync_size (g : Setup A D B Ω f w x₀ ℓ) (hτ : 0 < τ) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ SyncSize g τ α β := by
  let t := baseTime w x₀ τ
  have bt : t < Plane.T w x₀ := by unfold t baseTime; linarith
  have mono : StrictMonoOn (g.ref.track t) (Icc (-g.win.r) g.win.r) := by
    apply FromGraph.branch_strict (fun a _ => g.ref.track_deriv g.wave t a)
    intro a ha
    have hr : |a| < 2*g.ref.r := (abs_le.mpr ha).trans_lt (g.win.small.trans (by linarith [g.ref.width]))
    exact (add_pos_of_nonneg_of_pos (mul_nonneg g.ref.low.le (sq_nonneg a))
      (mul_pos g.ref.positive (sub_pos.mpr bt))).trans_le (g.ref.spacing hr bt.le).1
  have hr := g.win.radius
  have h₀ : (0 : ℝ) ∈ Icc (-g.win.r) g.win.r := ⟨by linarith,hr.le⟩
  have left := mono (left_mem_Icc.mpr (h₀.1.trans h₀.2)) h₀ (neg_lt_zero.mpr hr)
  have right := mono h₀ (right_mem_Icc.mpr (h₀.1.trans h₀.2)) hr
  let X := fun z : ℝ × ℝ × ℝ => g.ref.track (t/(1+z.1)) 0
  let Y := fun (a : ℝ) (z : ℝ × ℝ × ℝ) => g.ref.track (t/(1+z.2.1)) a
  let loss := fun z : ℝ × ℝ × ℝ => 2*(z.2.2*(g.ref.c/100))
  have cx : ContinuousAt X 0 := by
    unfold X Reference.track
    exact continuousAt_const.add ((continuousAt_const.div (continuousAt_const.add
      continuousAt_fst) (by simp)).mul continuousAt_const)
  have cy (a : ℝ) : ContinuousAt (Y a) 0 := by
    unfold Y Reference.track
    exact continuousAt_const.add ((continuousAt_const.div (continuousAt_const.add
      (continuous_snd.fst.continuousAt)) (by simp)).mul continuousAt_const)
  have cl : ContinuousAt loss 0 := by unfold loss; fun_prop
  have H : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ × ℝ),
      Y (-g.win.r) z + loss z < X z ∧ X z + loss z < Y g.win.r z :=
    (((cy _).add cl).eventually_lt cx (by simpa [Y,X,loss] using left)).and
      ((cx.add cl).eventually_lt (cy _) (by simpa [Y,X,loss] using right))
  obtain ⟨r,hp,hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp H
  refine ⟨r,r/10,hp,by positivity,?_⟩
  intro d e hd he
  refine hr (show (d,e,r) ∈ Metric.closedBall (0 : ℝ × ℝ × ℝ) r from ?_)
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
  simp only [Real.norm_eq_abs,abs_of_pos hp,max_le_iff]
  exact ⟨by linarith,by linarith,le_rfl⟩

/-- Only the initial restriction of the supplied continuous representative
is used. The physical comparison cone is specified separately. -/
def problem (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (Ω : Set E) (U₀ : Space 2 → E) : Problem 2 E := ⟨A,D,Ω,U₀,per,fun _ => ∅⟩

namespace Matches

variable {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
  {G : Separate (Parameter δ) 2 E} (M : Matches b c m G)

include M in
theorem cross (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (bound : δ ≤ β)
    (tol : SyncSize g τ α β) (small : ∀ i : Parameter δ, b.ξ J i ≤ α) : G.Cross := by
  intro i j y
  rw [M.pos,M.rad,M.base]
  have rate (k : Parameter δ) : |k.d y| ≤ 10*β :=
    (modes_bounds k.slope k.z y).1.trans (by linarith [k.radius])
  have cmp := tol _ _ (rate i) (rate j)
  have close (k : Parameter δ) (a) (ha : a ∈ Icc (-g.ref.r) g.ref.r) :
      |(c k).P (m k) 0 (baseTime w x₀ τ) y a -
        g.ref.track (baseTime w x₀ τ/(1+k.d y)) a| ≤ α*(g.ref.c/100) := by
    have hb := ((c k).frame_time hτ hT narrow y).1
    have ht : baseTime w x₀ τ ∈ Icc (baseTime w x₀ τ) ((c k).H y) := ⟨le_rfl,by linarith⟩
    exact ((c k).position_error (m k) hτ hT narrow y _ ht a ha).trans
      (mul_le_mul_of_nonneg_right (small k) (div_nonneg g.ref.positive.le (by norm_num)))
  have hr := g.ref.width
  have r := g.win.small
  have l := (abs_le.mp (close j (-g.win.r) ⟨by linarith,by linarith [g.win.radius]⟩)).2
  have u := (abs_le.mp (close j g.win.r ⟨by linarith [g.win.radius],r.le⟩)).1
  have mid := abs_le.mp (close i 0 ⟨by linarith,hr.le⟩)
  exact ⟨by linarith only [l,mid.1,cmp.1],by linarith only [u,mid.2,cmp.2]⟩

include M in
theorem onCuts (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    (narrow : 160*Plane.T w x₀ *δ ≤ τ) (hδ : 0 < δ)
    (bound : δ ≤ β) (tol : SyncSize g τ α β) (small : ∀ i : Parameter δ, b.ξ J i ≤ α) :
    Assembly.OnCuts (problem A D Ω (c (flat hδ)).U) b.K (2*Plane.T w x₀*(8*δ)) G := by
  have ht := hτ.trans hT
  have sz : δ ≤ 1/12 := by apply le_of_mul_le_mul_left _ ht; linarith
  refine ⟨?_,?_,by positivity,?_,M.cross hτ hT narrow bound tol small⟩
  · rw [M.field,M.top]
    exact fun i => (c i).asClassical
  · rw [M.field]
    exact fun i => (c i).same_trace (c (flat hδ)) sz
  · rw [M.top]
    exact fun i => (c i).lip hT

include M in
theorem periodic (hδ : 0 < δ) :
    Assembly.Periodic (problem A D Ω (c (flat hδ)).U) G := by
  constructor
  · intro i j p
    rw [M.top,transverse_shift]
    change (c i).S*(1+i.d (FullAtlas.transverse p + per j • (Pi.single j 1 : Plane))) =
      (c i).S*(1+i.d (FullAtlas.transverse p))
    unfold Parameter.d
    rw [modes_periodic _ j _]
  · rw [M.field]
    exact fun i => (c i).physical.periodic

end Matches

#print axioms Setup.sync_size
#print axioms Matches.onCuts
#print axioms Matches.periodic

end
end Cusp.FullClock
