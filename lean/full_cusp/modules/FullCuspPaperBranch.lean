import FullCuspSimple

/-!
# A common characteristic family on the amplitude strip

Choose the neighborhood of the simple eigenpair before choosing the time
window. The plane state stays in its inner half on a fixed label interval.
The state error and the transverse slopes use the zeroth and first graph
estimates, respectively. At the upper end of each fiber the slopes are the
continuous extensions of the derivatives at fixed time and label.
-/

namespace Cusp.FullClock
open Set Cartesian Filter FullCurrent FullAtlas FullAtlas.Cuts SimpleWave Branch
open FullMixed FullGraph Chain
open scoped Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
    {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
    {ℓ : E →L[ℝ] ℝ}
    {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
    {b : FrameData g N center radius τ} {J : Init E} {K ν C : ℝ}

namespace Foliation
variable (s : Foliation b J K ν C)

def levelSlope (x : Coord) : Plane := fun j =>
  (Pieces.limiting s.covered (fun i => physical (s.c i) (s.m i)) [some j.succ] x).1

structure PaperBranch (ρ r : ℝ) : Prop where
  contact : ∀ y, s.levelSlope (T s.covered y,y,(chart s.covered).center y) =
    Chart.slopes (s.positionDerivative y)
  continuous : ContinuousOn s.levelSlope (closed s.covered r)
  slope : ∀ y, ∀ t ∈ Ioo s.k.b (T s.covered y), ∀ a ∈ Icc (-r) r,
    s.levelSlope (t,y,a) = Chart.slopes (fderiv ℝ (posPart (graph s.covered)) (t,y,a))
  neighborhood : ∀ y, ∀ t ∈ Icc s.k.b (T s.covered y), ∀ a ∈ Icc (-r) r,
    dist (state s.covered 0 t y a,s.levelSlope (t,y,a)) (f x₀,0) < ρ

theorem branch_of_graph {L M ρ r : ℝ} (G : Geometry s.k) (hr : r ≤ G.r)
    (piece : Pieces s.k (fun i => physical (s.c i) (s.m i)) L)
    (small : ∀ a ∈ Icc (-r) r, dist (f (g.ref.ξ a),(0:Plane)) (f x₀,0) < ρ/2)
    (err : M ≤ ρ/2)
    (test : ∀ i y, ∀ t ∈ Icc s.k.b (s.k.H i y), ∀ a ∈ Ioo (-s.k.R) s.k.R,
      ∀ α : Word, α.length ≤ 10 → ‖mixed dir α (physical (s.c i) (s.m i)) (t,y,a) -
        mixed dir α (plane g) (t,y,a)‖ ≤ M) :
    s.PaperBranch ρ r := by
  have sub : Icc (-r) r ⊆ Icc (-G.r) G.r := Icc_subset_Icc (neg_le_neg hr) hr
  constructor
  · intro y
    let i := pick s.covered y
    have ht : T s.covered y ∈ Icc s.k.b (s.k.H i y) := ⟨(s.k.high' i y).le,le_rfl⟩
    have reg := piece.regular i y _ ht _ ((chart s.covered).inside y)
    funext j
    exact (first_parts reg (Chart.tangent j)).1.symm
  · refine continuousOn_pi.mpr fun j => ?_
    exact ((piece.continuous_limiting s.covered G
      (α := [some j.succ]) (by simp)).fst).mono fun _ hx => ⟨hx.1,sub hx.2⟩
  · intro y t ht a ha
    let i := pick s.covered y
    let F := physical (s.c i) (s.m i)
    have step := G.restrict (sub ha)
    have reg := piece.regular i y t (Ioo_subset_Icc_self ht) a step
    have same : posPart (graph s.covered) =ᶠ[𝓝 (t,y,a)] posPart F := by
      filter_upwards [piece.germ s.covered i y ht step] with z hz
      exact congrArg Prod.fst hz
    rw [same.fderiv_eq]
    funext j
    exact (first_parts reg (Chart.tangent j)).1.symm
  · intro y t ht a ha
    let i := pick s.covered y
    let F := physical (s.c i) (s.m i)
    have step := G.restrict (sub ha)
    have hm := test i y t ht a step [] (by simp)
    change ‖F (t,y,a) - plane g (t,y,a)‖ ≤ M at hm
    have nonneg := (norm_nonneg _).trans hm
    have val : (F (t,y,a)).2.1 = state s.covered 0 t y a :=
      congrArg (fun z : Triple E => z.2.1) (piece.glued_value s.covered y ht step).symm
    apply (dist_triangle _ (f (g.ref.ξ a),(0:Plane)) _).trans_lt
    refine (add_lt_add_of_le_of_lt ?_ (small a ha)).trans_eq (add_halves _)
    apply le_trans _ err
    rw [Prod.dist_eq,max_le_iff]
    constructor
    · rw [← val,dist_eq_norm]
      exact (norm_fst_le _).trans ((norm_snd_le _).trans hm)
    · rw [dist_zero_right,pi_norm_le_iff_of_nonneg nonneg]
      intro j
      have bound := test i y t ht a step [some j.succ] (by simp)
      rw [plane_transverse g ⟨j,by simp⟩,sub_zero] at bound
      exact (norm_fst_le _).trans bound

end Foliation

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 1200000 in
theorem Setup.paper_branch (g : Setup A D B Ω f w x₀ ℓ)
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (unit : ℓ (deriv f x₀) = 1) :
    ∃ (R : E × Plane → E × ℝ) (ρ r : ℝ), Selected A D ℓ f w x₀ R ρ ∧
      0 < r ∧ r ≤ g.win.r/2 ∧
      ∀ {τ : ℝ} {N : ℕ} {center radius : ℝ} (b : FrameData g N center radius τ),
        0 < τ → τ < Plane.T w x₀ → τ ≤ g.shapeTol →
        ∃ η : ℝ, 0 < η ∧ ∀ {J : Init E} {K ν C : ℝ} (s : Foliation b J K ν C),
          WeakPerturbation N per center radius J → size N center radius J ≤ η →
          (∀ y, s.SimpleAt R ρ y) ∧ s.PaperBranch ρ r := by
  obtain ⟨R,ρ,sel⟩ := sys.select_uniform prof ℓ unit
  have hρ := sel.positive
  have cp : Continuous (fun a => ((f (g.ref.ξ a),(0:Plane)),w (g.ref.ξ a))) :=
    ((prof.smooth.continuous.comp g.ref.smooth.continuous).prodMk continuous_const
    ).prodMk (prof.speed.continuous.comp g.ref.smooth.continuous)
  obtain ⟨σ,hσ,small⟩ := Metric.continuousAt_iff.mp (cp.continuousAt (x := (0:ℝ))) _ (half_pos hρ)
  let r := min (σ/2) (g.win.r/2)
  have hr : r ≤ g.win.r/2 := min_le_right _ _
  have inner (a : ℝ) (ha : a ∈ Icc (-r) r) :
      dist (f (g.ref.ξ a),(0:Plane)) (f x₀,0) < ρ/2 := by
    have near : dist a 0 < σ := by
      rw [Real.dist_eq,sub_zero]
      exact ((abs_le.mpr ha).trans (min_le_left _ _)).trans_lt (half_lt_self hσ)
    have close := small near
    rw [g.ref.center,Prod.dist_eq,max_lt_iff] at close
    exact close.1
  refine ⟨R,ρ,r,sel,lt_min (half_pos hσ) (half_pos g.win.radius),hr,?_⟩
  intro τ N center radius b hτ hT tight
  obtain ⟨L,hL,touch⟩ := b.contact_bound hτ hT tight
  obtain ⟨_,_,pieces⟩ := pieces_uniform b hτ hT
  obtain ⟨U,hU,errors⟩ := b.graph_errors hτ hT _ (half_pos g.ref.positive)
  let η := min (σ/2/L) (ρ/2/U)
  refine ⟨η,by unfold η; positivity,?_⟩
  intro J K ν C s orig norm
  let G := s.geometry hτ hT tight
  have jet := errors s.positive s.matchData s.narrow orig G le_rfl s.covered
  have p := pieces s.matchData s.narrow
  have err : U * size N center radius J ≤ ρ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hU).mp (le_min_iff.mp norm).2
  refine ⟨?_,s.branch_of_graph G hr p inner err jet⟩
  intro y
  let a := (chart s.covered).center y
  have label : |a| ≤ L * size N center radius J := by
    have z := touch s.positive s.matchData s.narrow s.small orig s.covered y
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans z |>.trans'
      (le_add_of_nonneg_left (abs_nonneg _))
  have near : dist a 0 < σ := by
    rw [Real.dist_eq,sub_zero]
    apply label.trans_lt
    rw [mul_comm]
    exact ((le_div_iff₀ hL).mp (le_min_iff.mp norm).1).trans_lt (half_lt_self hσ)
  have plane_close := small near
  rw [g.ref.center,Prod.dist_eq,max_lt_iff] at plane_close
  obtain ⟨field,rate⟩ := s.roof_close p y (fun i => jet i y)
  apply s.simple_of_near sys hτ hT sel y
  · exact (dist_triangle _ (f (g.ref.ξ a),(0:Plane)) _).trans_lt
      ((add_lt_add_of_le_of_lt (field.trans err) plane_close.1).trans_eq (add_halves _))
  · rw [← Real.dist_eq]
    exact (dist_triangle _ (w (g.ref.ξ a)) _).trans_lt
      ((add_lt_add_of_le_of_lt (rate.trans err) plane_close.2).trans_eq (add_halves _))

end
end Cusp.FullClock

#print axioms Cusp.FullClock.Setup.paper_branch
