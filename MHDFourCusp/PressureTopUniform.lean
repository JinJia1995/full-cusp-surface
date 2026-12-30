import MHDFourCusp.PressureTopBalance
import HighUniform

/-!
# Uniform bounds on the top-order linear terms

A compact range for (U,J,K,V,W) and bounds on its first derivatives
give a single constant for every derivative word. The range may meet
J=0. In particular, the estimate does not involve the reciprocal of
the minimum spacing. Near each of the four magnetosonic branches we
construct such a range using the pressure normalization.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Dir partialD)
open StripNorm (HighRange UniformTest localCost)
open scoped ContDiff

namespace Top
def form (z : Q) := metric z.1

theorem form_smooth {z : Q} (hz : z.1 ∈ Ω) : ContDiffAt ℝ 1 form z :=
  ((metric_smooth hz).of_le (by simp)).comp z contDiffAt_id.fst

def Range (e : Eigen) (K : Set Q) (D P CD : ℝ) :=
  HighRange (symbols e) form none normalIndex sideIndex K D P CD
end Top

open Top
variable {q : Chart} {x : Point} {α : Word} {K : Set Q} {P M L D CD : ℝ}

namespace Smooth
variable (h : Smooth q x)
include h

theorem partial_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Q → E} (hf : DifferentiableAt ℝ f (state q x)) (j : Dir) :
    partialD j (f ∘ state q) x = fderiv ℝ f (state q x) (gradient (state q) x (index j)) := by
  have hd := h.packed.differentiableAt (by simp)
  rw [PressureEnergy.partial_eq (hf.comp x hd), fderiv_comp x hf hd,
    ContinuousLinearMap.comp_apply, vec_eq]
  rfl

theorem partial_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Q → E} (hf : ContDiffAt ℝ ∞ f (state q x))
    (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D)
    (hp : ‖fderiv ℝ f (state q x)‖ * D ≤ P) (j : Dir) :
    ‖partialD j (f ∘ state q) x‖ ≤ P := by
  rw [h.partial_comp (hf.differentiableAt (by simp))]
  exact ((fderiv ℝ f (state q x)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hd _) (_root_.norm_nonneg _)).trans hp)

theorem first_bound (s : Range q.e K D P CD) (hk : state q x ∈ K)
    (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D) :
    LocalOperator.Bounds (c q x) ((base q).change x) P ∧
    (∀ j, ‖dR q x j‖ ≤ P) ∧ ∀ j, |dJ q x j| ≤ P := by
  have hv := s.derivative.bounds _ hk
  have hs := h.regular.smooth
  refine ⟨⟨hv.normal,hv.speed,hv.slope,hv.polar,hv.shift,hv.transverse,?_,?_,?_⟩,?_,?_⟩
  · exact h.partial_bound hs.M hd hv.dM
  · exact fun j i => h.partial_bound (hs.transverse i) hd (hv.dC i) j
  · exact h.partial_bound hs.V hd hv.dV
  · exact h.partial_bound hs.R hd hv.dR
  · intro j
    rw [← Real.norm_eq_abs]
    exact h.partial_bound hs.J hd hv.dJ j

theorem defect_bound (s : Range q.e K D P CD) (hk : state q x ∈ K)
    (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D) (α : Word) (v : State) :
    |defect q α x v| ≤ CD * A q x v v := by
  obtain ⟨H,hH⟩ := s.flux.cost
  obtain ⟨hf,hc⟩ := hH _ hk
  let F := ColumnFlux.matrixCurve ((base q).curve (field q α) x) ((base q).S x)
  have h₁ (j : Dir) : |deriv (F j) 0 v v| ≤
      StripNorm.derivativeNorm (StripNorm.fluxMatrix (symbols q.e) form j) (state q x) *
      D * ‖v‖^2 := by
    let T := StripNorm.fluxMatrix (symbols q.e) form j
    have he : deriv (F j) 0 = fderiv ℝ T (state q x) (gradient (state q) x (index j)) :=
      h.partial_comp ((StripNorm.fluxMatrix_smooth h.regular (s.flux.metric _ hk) j).differentiableAt
        le_rfl) j
    have hm : ‖deriv (F j) 0‖ ≤ StripNorm.derivativeNorm T (state q x) * D := by
      rw [he]
      exact StripNorm.derivativeNorm_bound T _ (hd _)
    rw [← Real.norm_eq_abs, sq, ← mul_assoc]
    exact ((deriv (F j) 0).le_opNorm₂ v v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (_root_.norm_nonneg _)) (_root_.norm_nonneg _))
  have h₂ : |defect q α x v| ≤ StripNorm.fluxSlope (symbols q.e) form (state q x) * D * ‖v‖^2 := by
    unfold Top.defect ColumnFlux.defect StripNorm.fluxSlope
    simp only [add_mul, Finset.sum_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (h₁ .t) (h₁ .a)))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h₁ (.y i))))
  have hp := mul_nonneg (StripNorm.fluxSlope_nonneg (symbols q.e) form (state q x)) s.flux.graph
  refine h₂.trans ((mul_le_mul_of_nonneg_left (hf v) hp).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (ConeSpeed.metric_nonneg h.valid.ambient _)

set_option maxHeartbeats 380000 in
theorem uniform_coefficient (s : Range q.e K D P CD) (g : UniformTest (symbols q.e) form K M L)
    (hk : state q x ∈ K) (hd : ∀ j, ‖gradient (state q) x j‖ ≤ D) (hj : q.J x ≤ 1)
    (hn : 2 ≤ α.length) :
    |coefficient q α x| ≤ (2 * localCost (Fin 2) M L P + CD) * normSq q α x := by
  obtain ⟨δ,hδ,hb⟩ := g.estimates
  obtain ⟨he,hl⟩ := hb _ hk h.valid.positive.le hj
  obtain ⟨h₁,h₂,h₃⟩ := h.first_bound s hk hd
  have hc := StripNorm.Frozen.pieces_bound
    (s.linear (state q x,gradient (state q) x) hk hd) (c q x) (field q α x)
  refine h.coefficient_bound hn (StripNorm.localCost_pos (Fin 2) M L P) ?_
    (h.defect_bound s hk hd α)
  let j := h.tested hn 1
  have hv : j.c.ℓ j.u.v = 0 := h.gauge_V α
  refine StripNorm.jet_local_square (M := M) (H := L) (P := P) (s := δ)
    j ?_ ?_ hδ ?_ ?_ hv s.derivative.one ?_ ?_ ?_ ?_ ?_ ?_
  · exact he
  · exact hl
  · have ea : j.A = form (state q x) := rfl
    rw [ea]
    exact g.form (state q x) hk
  · exact hj
  · exact h₁
  · exact h₂
  · exact h₃
  · exact hc.1
  · exact hc.2.1
  · exact hc.2.2
end Smooth


namespace Top

/-- The coefficient in front of the unweighted column norm is chosen
before either the solution or its differentiation order. -/
def Controlled (e : Eigen) (u : State) (r R D C : ℝ) : Prop :=
  ∀ {q : Chart} {x : Point}, q.e = e → Smooth q x →
    dist (q.args x) (u,0) ≤ r → ‖state q x‖ ≤ R →
    (∀ j, ‖gradient (state q) x j‖ ≤ D) → q.J x ≤ 1 →
    ∀ {α : Word}, 2 ≤ α.length → |coefficient q α x| ≤ C * normSq q α x

variable {e : Eigen} {i : Family} {u : State} {d : ℝ}

/-- Compact coefficient range common to the highest and lower order tests.
Only the state and slope determine the spectral gap. No lower bound on J
enters the set K. -/
theorem compact (h : e.Magnetosonic i u d) (hu : u ∈ oblique) :
    ∃ r > (0:ℝ), ∀ R : ℝ, ∃ K W : Set Q, NormalRows.Region (symbols e) K W ∧
      (∀ z ∈ K, z.1 ∈ Ω) ∧
      (∀ {q : Chart} {x : Point}, dist (q.args x) (u,0) ≤ r →
        ‖state q x‖ ≤ R → state q x ∈ K) ∧
      ∃ M L : ℝ, UniformTest (symbols e) form K M L := by
  let p : PressureRows.Args := (u,0)
  have dom : ∀ᶠ w in 𝓝 p, w.1 ∈ Ω :=
    (continuous_fst.tendsto p).eventually (domain_open.mem_nhds hu.1)
  obtain ⟨ρ,hρ,good⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.smooth.and dom)
  refine ⟨ρ/2,half_pos hρ,?_⟩
  intro R
  let f : Q → PressureRows.Args := Normal.Symbols.uk
  have hf : Continuous f :=
    continuous_fst.prodMk (continuous_snd.fst.snd)
  let K := Metric.closedBall (0:Q) R ∩ f ⁻¹' Metric.closedBall p (ρ/2)
  let W := f ⁻¹' Metric.ball p ρ
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (Metric.isClosed_closedBall.preimage hf)
  have inc : K ⊆ W := by
    intro z hz
    have ha : dist (f z) p ≤ ρ/2 := hz.2
    exact ha.trans_lt (half_lt_self hρ)
  have H : NormalRows.Region (symbols e) K W := by
    refine ⟨hk,Metric.isOpen_ball.preimage hf,inc,?_,?_⟩
    · intro z hz
      obtain ⟨⟨hs,hv,_⟩,ha⟩ := @good (f z) (Metric.ball_subset_closedBall hz)
      exact symbol_regular ha hs hv
    · intro z hz
      obtain ⟨⟨_,_,reg,ker⟩,ha⟩ := @good (f z) (Metric.ball_subset_closedBall (inc hz))
      exact ⟨Cusp.Branch.bilinear (metric z.1),reg.unit.self_of_nhds,
        metric_comm _,metric_pos ha,symmetric.shifted_adjoint (f z) ha _,ker⟩
  have ha (z) (hz : z ∈ K) : z.1 ∈ Ω :=
    (@good (f z) (Metric.ball_subset_closedBall (inc hz))).2
  have hs (z) (hz : z ∈ K) := form_smooth (ha z hz)
  obtain ⟨M,L,g⟩ := StripNorm.uniform_test (S := form) H
    (fun z hz => (hs z hz).continuousAt.continuousWithinAt)
    (fun z hz => metric_pos (ha z hz)) (fun z _ => metric_comm z.1)
  exact ⟨K,W,H,ha,fun hw hR =>
    ⟨Metric.mem_closedBall.mpr (by simpa using hR),hw⟩,M,L,g⟩

theorem uniform (h : e.Magnetosonic i u d) (hu : u ∈ oblique) :
    ∃ r > (0 : ℝ), ∀ R D : ℝ, 0 ≤ D → ∃ C > (0 : ℝ), Controlled e u r R D C := by
  obtain ⟨r,hr,pack⟩ := compact h hu
  refine ⟨r,hr,?_⟩
  intro R D hD
  obtain ⟨K,W,region,ha,incl,M,L,g⟩ := pack R
  have hk := region.compact
  have hs (z) (hz : z ∈ K) := form_smooth (ha z hz)
  obtain ⟨P,CD,s⟩ := g.high_range hk hs none normalIndex sideIndex hD
  refine ⟨2 * localCost (Fin 2) M L P + CD,
    add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (StripNorm.localCost_pos _ _ _ _))
      s.flux.nonneg,?_⟩
  intro q x he hq hw hR hd hj α hn
  have hK := incl hw hR
  subst e
  exact hq.uniform_coefficient s g hK hd hj hn

/-- In particular the compact bounds are available for every family. -/
theorem branches (i : Family) (hu : u ∈ oblique) (hd : d ≠ 0) :
    ∃ e : Eigen, e.Magnetosonic i u d ∧
      ∃ r > (0 : ℝ), ∀ R D : ℝ, 0 ≤ D → ∃ C > (0 : ℝ), Controlled e u r R D C := by
  obtain ⟨e,h⟩ := PressureRows.Eigen.magnetosonic i hu hd
  exact ⟨e,h,uniform h hu⟩

end Top
end MHDFourCusp.MHD.PressureWord
end

