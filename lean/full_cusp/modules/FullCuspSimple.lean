import FullCuspGradient
import FullCuspGraph
import FullCuspContact
import FullCuspOutcome

/-!
# Identification of the selected simple family at every contact

An eigenpair at the roof by itself would not identify the family. The
selection below gives a common spectral window, fixed before the datum.
In that window injectivity of a bordered linear operator identifies
both the normalized vector and its speed, with no additional smallness
assumption on that vector. The sign of the speed derivative along the
state eigenvector follows from the plane profile and continuity.
-/
namespace Cusp.Branch
open Set Filter
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
    {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
    {ℓ : E →L[ℝ] ℝ}

structure Selected (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E)
    (ℓ : E →L[ℝ] ℝ) (f : ℝ → E) (w : ℝ → ℝ) (x₀ : ℝ)
    (R : E × (Fin n → ℝ) → E × ℝ) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  center : R (f x₀,0) = (deriv f x₀,w x₀)
  selected : ∀ᶠ x in 𝓝 x₀, w x = (R (f x,0)).2
  smooth : ∀ p, dist p (f x₀,0) < ρ → ContDiffAt ℝ ∞ R p
  label : ∀ p, dist p (f x₀,0) < ρ → ℓ (R p).1 = 1
  simple : ∀ p, dist p (f x₀,0) < ρ →
    LinearMap.ker (pencil A D p - (R p).2 • ContinuousLinearMap.id ℝ E).toLinearMap =
      Submodule.span ℝ ({(R p).1} : Set E)
  genuine : ∀ p, dist p (f x₀,0) < ρ → fderiv ℝ (fun q => (R q).2) p ((R p).1,0) < 0
  unique : ∀ p, dist p (f x₀,0) < ρ → ∀ (r : E) (v : ℝ), |v-w x₀| < ρ →
    ℓ r = 1 → pencil A D p r = v • r → (r,v) = R p

theorem branch_genuine (prof : Profile A f w x₀ Ω) (R : E × (Fin n → ℝ) → E × ℝ)
    (base : R (f x₀,0) = (deriv f x₀,w x₀)) (smooth : ContDiffAt ℝ ∞ R (f x₀,0))
    (sel : ∀ᶠ x in 𝓝 x₀, w x = (R (f x,0)).2) :
    ∀ᶠ p in 𝓝 (f x₀,(0 : Fin n → ℝ)), fderiv ℝ (fun q => (R q).2) p ((R p).1,0) < 0 := by
  let W := fun p => (R p).2
  let p₀ := (f x₀,(0 : Fin n → ℝ))
  have arc : HasDerivAt (fun x => (f x,(0 : Fin n → ℝ))) (deriv f x₀,0) x₀ :=
    ((prof.smooth.differentiable (by simp) _).hasDerivAt).prodMk (hasDerivAt_const _ _)
  have cw : ContDiffAt ℝ ∞ W p₀ := smooth.snd
  have left0 := (cw.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq x₀ arc rfl
  have left : HasDerivAt w (fderiv ℝ W p₀ (deriv f x₀,0)) x₀ :=
    left0.congr_of_eventuallyEq sel
  have sign : fderiv ℝ W p₀ ((R p₀).1,0) < 0 := by
    rw [show R p₀ = _ from base,← left.deriv]
    exact prof.negative
  have near : ContinuousAt (fun p => fderiv ℝ W p ((R p).1,0)) p₀ :=
    ((cw.fderiv_right (m := 0) (by simp)).clm_apply
      ((smooth.fst.of_le (by simp)).prodMk contDiffAt_const)).continuousAt
  exact near.eventually (gt_mem_nhds sign)

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
theorem Symmetric.select_uniform (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    ∃ R ρ, Selected A D ℓ f w x₀ R ρ := by
  obtain ⟨R,base,near,sel⟩ := sys.solve prof ℓ unit
  let p₀ := (f x₀,(0 : Fin n → ℝ))
  let z₀ := (p₀,w x₀)
  let L := pencil A D
  let F := residual L ℓ
  let arg := fun z : (E × (Fin n → ℝ)) × ℝ => (z.1,(R z.1).1,z.2)
  let incl := ContinuousLinearMap.inr ℝ (E × (Fin n → ℝ)) (E × ℝ)
  let H := fun z => (fderiv ℝ F (arg z)).comp incl
  have safe : p₀.1 ∈ Ω := prof.range _
  have target : ∀ᶠ p in 𝓝 p₀, p.1 ∈ Ω :=
    (continuous_fst.tendsto p₀).eventually (sys.domain.mem_nhds safe)
  have inj : Function.Injective (H z₀) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    change fderiv ℝ F (arg z₀) (0,u) = 0 at hu
    rw [residual_deriv _ _ _ (sys.pencil_smooth _ safe)] at hu
    change (pencil A D (f x₀,0) u.1 - w x₀ • u.1 -
      u.2 • (R (f x₀,0)).1, ℓ u.1) = 0 at hu
    rw [base,pencil_plane] at hu
    exact constrained_injective _ _ _ _ _ (sys.positive _ safe)
      (sys.adjA _ safe) (prof.wave x₀) prof.simple unit u hu
  have ca : ContDiffAt ℝ ∞ arg z₀ := contDiffAt_fst.prodMk
    ((near.self_of_nhds.1.fst.comp z₀ contDiffAt_fst).prodMk contDiffAt_snd)
  have cF : ContDiffAt ℝ ∞ F (arg z₀) := residual_smooth _ _ _ (sys.pencil_smooth _ safe)
  have ch : ContinuousAt H z₀ := (((cF.fderiv_right (m := 0) (by simp)).comp z₀
    (ca.of_le (by simp))).clm_comp contDiffAt_const).continuousAt
  obtain ⟨ρ,hρ,local_inj⟩ := Metric.eventually_nhds_iff.mp
    (ch.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds inj))
  obtain ⟨σ,hσ,reg⟩ := Metric.eventually_nhds_iff.mp
    (near.and ((branch_genuine prof R base near.self_of_nhds.1 sel).and target))
  refine ⟨R,min σ ρ,lt_min hσ hρ,base,sel,fun _ hp => (reg (lt_min_iff.mp hp).1).1.1,
    fun _ hp => (reg (lt_min_iff.mp hp).1).1.2.1,
    fun _ hp => (reg (lt_min_iff.mp hp).1).1.2.2,
    fun _ hp => (reg (lt_min_iff.mp hp).1).2.1,?_⟩
  intro p hp r v hv hr he
  obtain ⟨⟨_,label,ker⟩,_,inΩ⟩ := reg (lt_min_iff.mp hp).1
  have same : Function.Injective (H (p,v)) := local_inj (by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨(lt_min_iff.mp hp).2,(lt_min_iff.mp hv).2⟩)
  have vector : (R p).1 ∈ LinearMap.ker (pencil A D p -
      (R p).2 • ContinuousLinearMap.id ℝ E).toLinearMap := by
    rw [ker]
    exact Submodule.subset_span (mem_singleton _)
  have eig : pencil A D p (R p).1 = (R p).2 • (R p).1 := sub_eq_zero.mp vector
  rw [← sub_eq_zero]
  apply (injective_iff_map_eq_zero _).mp same
  change fderiv ℝ F (arg (p,v)) (0,((r,v)-R p)) = 0
  rw [residual_deriv _ _ _ (sys.pencil_smooth _ inΩ)]
  change (pencil A D p (r-(R p).1) - v • (r-(R p).1) -
    (v-(R p).2) • (R p).1,ℓ (r-(R p).1)) = 0
  rw [map_sub,map_sub,he,eig,label,hr,sub_self,smul_sub,sub_smul]
  exact Prod.ext (by simp only [Prod.fst_zero];abel) rfl

end
end Cusp.Branch
#print axioms Cusp.Branch.Symmetric.select_uniform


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

theorem plane_time (g : Setup A D B Ω f w x₀ ℓ) (t : ℝ) (y : Plane) (a : ℝ) :
    (mixed dir [none] (plane g) (t,y,a)).1 = w (g.ref.ξ a) := by
  have line : HasDerivAt (fun s : ℝ => (s,y,a)) (dir none) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (y,a))
  have hd := (((plane_smooth g).differentiable (by simp) (t,y,a)).hasFDerivAt
    ).comp_hasDerivAt t line
  have h : HasDerivAt (fun s => (plane g (s,y,a)).1)
      (mixed dir [none] (plane g) (t,y,a)).1 t := hd.fst
  have hw : HasDerivAt (fun s => (plane g (s,y,a)).1) (w (g.ref.ξ a)) t := by
    simpa only [one_mul] using
      (((hasDerivAt_id' t).mul_const (w (g.ref.ξ a))).const_add (g.ref.ξ a))
  exact h.unique hw

namespace Foliation

variable (s : Foliation b J K ν C)

def roofU (y : Plane) : E :=
  (chart s.covered).Q 0 (T s.covered y) y ((chart s.covered).center y)

def roofParam (y : Plane) : E × Plane := (s.roofU y,Chart.slopes (s.positionDerivative y))

def SimpleAt (R : E × Plane → E × ℝ) (ρ : ℝ) (y : Plane) : Prop :=
  let v := Chart.velocity (s.positionDerivative y)
  let p := s.roofParam y
  let r := Geometry.vector s.covered y
  dist p (f x₀,0) < ρ ∧ |v - w x₀| < ρ ∧ ℓ r = 1 ∧
    (r,v) = R p ∧ pencil A D p r = v • r ∧
    LinearMap.ker (pencil A D p - v • ContinuousLinearMap.id ℝ E).toLinearMap =
      Submodule.span ℝ ({r} : Set E) ∧
    fderiv ℝ (fun q => (R q).2) p (r,0) < 0 ∧
    ∀ d, Tendsto ((chart s.covered).scaledColumn y d) ((chart s.covered).incoming y)
      (𝓝 (Chart.conormal v p.2 d • r))

theorem simple_of_near (sys : Symmetric A D B Ω)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀)
    {R : E × Plane → E × ℝ} {ρ : ℝ} (sel : Selected A D ℓ f w x₀ R ρ)
    (y : Plane) (hp : dist (s.roofParam y) (f x₀,0) < ρ)
    (hv : |Chart.velocity (s.positionDerivative y) - w x₀| < ρ) : s.SimpleAt R ρ y := by
  let v := Chart.velocity (s.positionDerivative y)
  let p := s.roofParam y
  let r := Geometry.vector s.covered y
  let Z := chart s.covered
  haveI : (Z.incoming y).NeBot := by unfold Chart.incoming; infer_instance
  have ev := s.matchData.safe_pde s.covered y
  have safe := b.inside (b.compact.isClosed.mem_of_tendsto (Z.incoming_state y)
    (ev.mono fun _ e => e.1))
  have lim : ∀ d, Tendsto (Z.scaledColumn y d) (Z.incoming y) (𝓝 (Chart.conormal v p.2 d • r)) :=
    Z.scaled_limit (s.matchData.liftAlong hτ hT s.narrow s.covered y)
  have eig : pencil A D p r = v • r := by
    have eq := Z.characteristic lim (ev.mono fun _ e => e.2) (sys.longitudinal _ safe).continuousAt
      (fun j => (sys.transverse j _ safe).continuousAt)
    simp only [pencil,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply]
    exact eq
  have norm : ℓ r = 1 := by
    rw [← s.matchData.label]
    exact Z.normalization y _ (Z.topMem y) _ (Z.inside y)
  have pair : (r,v) = R p := sel.unique p hp r v hv norm eig
  refine ⟨hp,hv,norm,pair,eig,?_,?_,lim⟩
  · simpa only [← pair] using sel.simple p hp
  · simpa only [← pair] using sel.genuine p hp

theorem roof_close {L M : ℝ}
    (piece : Pieces s.k (fun i => physical (s.c i) (s.m i)) L)
    (y : Plane)
    (test : ∀ i, ∀ t ∈ Icc s.k.b (s.k.H i y), ∀ a ∈ Ioo (-s.k.R) s.k.R,
      ∀ α : Word, α.length ≤ 10 → ‖mixed dir α (physical (s.c i) (s.m i)) (t,y,a) -
        mixed dir α (plane g) (t,y,a)‖ ≤ M) :
    let a := (chart s.covered).center y
    dist (s.roofParam y) (f (g.ref.ξ a),0) ≤ M ∧
    dist (Chart.velocity (s.positionDerivative y)) (w (g.ref.ξ a)) ≤ M := by
  let Z := chart s.covered
  let a := Z.center y
  let i := pick s.covered y
  let t := T s.covered y
  let F := physical (s.c i) (s.m i)
  have ht : t ∈ Icc s.k.b (s.k.H i y) := ⟨(s.k.high' i y).le,le_rfl⟩
  have ha : a ∈ Ioo (-s.k.R) s.k.R := Z.inside y
  have reg := piece.regular i y t ht a ha
  have hf (j : Cartesian.Index 2) :
      |s.positionDerivative y (dir j) - (mixed dir [j] (plane g) (t,y,a)).1| ≤ M := by
    change |fderiv ℝ (posPart F) (t,y,a) (dir j) - _| ≤ M
    rw [(first_parts reg (dir j)).1,← Real.norm_eq_abs]
    exact (norm_fst_le _).trans (test i t ht a ha [j] (by simp))
  have val : (F (t,y,a)).2.1 = s.roofU y := by
    change (physical _ _ _).2.1 = state s.covered 0 t y a
    rw [piece.value i y t ht a ha,state_eq s.covered 0 y t ht a (Ioo_subset_Icc_self ha)]
  have hm := test i t ht a ha [] (by simp)
  change ‖F (t,y,a) - plane g (t,y,a)‖ ≤ M at hm
  have norm := (norm_nonneg _).trans hm
  dsimp only
  constructor
  · rw [Prod.dist_eq,max_le_iff]
    change dist (s.roofU y) (f (g.ref.ξ a)) ≤ M ∧ dist (Chart.slopes (s.positionDerivative y)) 0 ≤ M
    constructor
    · rw [← val,dist_eq_norm]
      exact (norm_fst_le _).trans ((norm_snd_le _).trans hm)
    · rw [dist_zero_right,pi_norm_le_iff_of_nonneg norm]
      intro j
      have bound := hf (some j.succ)
      rw [plane_transverse g ⟨j,by simp⟩,Prod.fst_zero,sub_zero] at bound
      rw [Real.norm_eq_abs]
      exact bound
  · rw [Real.dist_eq]
    have bound := hf none
    rw [plane_time] at bound
    exact bound

end Foliation


variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 900000 in
/-- The same smooth branch and open spectral window apply at every
transverse position for every datum below the indicated threshold. -/
theorem FrameData.simple_uniform (b : FrameData g N center radius τ)
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (unit : ℓ (deriv f x₀) = 1)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) :
    ∃ (R : E × Plane → E × ℝ) (ρ η : ℝ), Selected A D ℓ f w x₀ R ρ ∧ 0 < η ∧
      ∀ {J : Init E} {K ν C : ℝ} (s : Foliation b J K ν C),
        WeakPerturbation N per center radius J → size N center radius J ≤ η →
        ∀ y, s.SimpleAt R ρ y := by
  obtain ⟨R,ρ,sel⟩ := sys.select_uniform prof ℓ unit
  have hρ := sel.positive
  have ht := half_pos hρ
  have cp : Continuous (fun a => ((f (g.ref.ξ a),(0:Plane)),w (g.ref.ξ a))) :=
    ((prof.smooth.continuous.comp g.ref.smooth.continuous).prodMk continuous_const
    ).prodMk (prof.speed.continuous.comp g.ref.smooth.continuous)
  obtain ⟨σ,hσ,small⟩ := Metric.continuousAt_iff.mp (cp.continuousAt (x := (0:ℝ))) _ ht
  obtain ⟨L,hL,touch⟩ := b.contact_bound hτ hT tight
  obtain ⟨_,_,pieces⟩ := pieces_uniform b hτ hT
  obtain ⟨U,hU,errors⟩ := b.graph_errors hτ hT _ (half_pos g.ref.positive)
  let η := min (σ/2/L) (ρ/2/U)
  refine ⟨R,ρ,η,sel,by unfold η; positivity,?_⟩
  intro J K ν C s orig norm y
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
  let G := s.geometry hτ hT tight
  have jet := errors s.positive s.matchData s.narrow orig G le_rfl s.covered
  have p := pieces s.matchData s.narrow
  obtain ⟨field,rate⟩ := s.roof_close p y (fun i => jet i y)
  have err : U * size N center radius J ≤ ρ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hU).mp (le_min_iff.mp norm).2
  apply s.simple_of_near sys hτ hT sel y
  · exact (dist_triangle _ (f (g.ref.ξ a),(0:Plane)) _).trans_lt
      ((add_lt_add_of_le_of_lt (field.trans err) plane_close.1).trans_eq (add_halves _))
  · rw [← Real.dist_eq]
    exact (dist_triangle _ (w (g.ref.ξ a)) _).trans_lt
      ((add_lt_add_of_le_of_lt (rate.trans err) plane_close.2).trans_eq (add_halves _))

end
end Cusp.FullClock
#print axioms Cusp.FullClock.FrameData.simple_uniform

