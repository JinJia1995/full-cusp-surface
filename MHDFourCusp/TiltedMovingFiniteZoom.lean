import MHDFourCusp.TiltedMovingIntegrated
import MHDFourCusp.TiltedMovingClosed
import MHDFourCusp.TiltedMovingLetters

/-!
# Similarity coordinates in the common strip of finite-order solutions

A closed-strip derivative is continuous all the way to the terminal
label. Its restrictions to shrinking moving intervals converge uniformly
although neither a modulus nor differentiability of the minimizer is used.
All differentiations below use the pressure direction at fixed angle.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8400
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Zoom
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X ea et)
open Roof (closedStrip openStrip open_slab unique_closed open_sub_closed)
open Lifted (readSpacing)
open scoped ContDiff

variable {r τ d δ R L : ℝ} {z : Angles} {A : ℝ → ℝ}
  {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}

theorem strip_profile {E : Type} [NormedAddCommGroup E] {f : X → E}
    (hd : 0 < δ) (hR : 0 < R) (inside : L ∈ Ioo (-r) r)
    (lim : Tendsto A (𝓝[<] τ) (𝓝 L)) (d : ℝ)
    (reg : ContinuousOn f (closedStrip (-r) r δ)) :
    TendstoUniformlyOn (fun t s => f (t-τ,z,label A d τ t s)) (fun _ => f (0,z,L))
      (𝓝[<] τ) (Icc (-R) R) := by
  have top : (0,z,L) ∈ closedStrip (-r) r δ := ⟨⟨neg_lt_zero.mpr hd,le_rfl⟩,inside⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨η,hη,near⟩ := Metric.continuousWithinAt_iff.mp (reg _ top) ε he
  have late : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo (τ-δ) τ :=
    Ioo_mem_nhdsLT (sub_lt_self _ hd)
  have small : ∀ᶠ t in 𝓝[<] τ, dist t τ < η :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hη)
  have room := shrinks hR lim d
    (inter_mem (isOpen_Ioo.mem_nhds inside) (Metric.ball_mem_nhds L hη))
  filter_upwards [late,small,room] with t ht ts rs
  intro s hs
  rw [dist_comm]
  apply near (show (t-τ,z,label A d τ t s) ∈ closedStrip (-r) r δ from
    ⟨⟨by change -δ < t-τ; linarith only [ht.1],sub_nonpos.mpr ht.2.le⟩,(rs s hs).1⟩)
  rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_self]
  refine ⟨?_,hη,(rs s hs).2⟩
  rwa [Real.dist_eq,sub_zero,← Real.dist_eq]

theorem strip_letters
    (sx : ContDiffOn ℝ 10 Φ (closedStrip (-r) r δ))
    (sf : ContDiffOn ℝ 10 F (closedStrip (-r) r δ))
    (sg : ContDiffOn ℝ 10 G (closedStrip (-r) r δ))
    (der : ∀ y ∈ closedStrip (-r) r δ,
      fderivWithin ℝ Φ (closedStrip (-r) r δ) y ea = (F y).2.1.1 ∧
      fderivWithin ℝ F (closedStrip (-r) r δ) y ea = G y ea)
    {t v : ℝ} (ht : t ∈ Ioo (τ-δ) τ) (hv : v ∈ Ioo (-r) r) :
    let x : ℝ → X := fun l => (t-τ,z,l)
    let y := x v
    HasDerivAt (fun l => Φ (x l)) (F y).2.1.1 v ∧
    HasDerivAt (fun l => (F (x l)).2.1.1) (G y ea).2.1.1 v ∧
    HasDerivAt (fun l => (G (x l) ea).2.1.1)
      (fderivWithin ℝ G (closedStrip (-r) r δ) y ea ea).2.1.1 v ∧
    HasDerivAt (fun l => (F (x l)).1) (G y ea).1 v := by
  intro x y
  have openAt : y ∈ openStrip (-r) r δ :=
    ⟨⟨by change -δ < t-τ; linarith only [ht.1],sub_neg.mpr ht.2⟩,hv⟩
  have hy := open_sub_closed _ _ _ openAt
  have near : closedStrip (-r) r δ ∈ 𝓝 y :=
    mem_of_superset ((isOpen_Ioo.prod (open_slab _ _)).mem_nhds openAt) (open_sub_closed _ _ _)
  have line : HasDerivAt x ea v :=
    (hasDerivAt_const v (t-τ)).prodMk ((hasDerivAt_const v z).prodMk (hasDerivAt_id' v))
  have px := (((sx.differentiableOn (by decide) y hy).hasFDerivWithinAt.hasFDerivAt near).comp_hasDerivAt v line)
  have pf := (((sf.differentiableOn (by decide) y hy).hasFDerivWithinAt.hasFDerivAt near).comp_hasDerivAt v line)
  have pg := (((sg.differentiableOn (by decide) y hy).hasFDerivWithinAt.hasFDerivAt near).comp_hasDerivAt v line)
  change HasDerivAt (fun l => Φ (x l)) (fderivWithin ℝ Φ (closedStrip (-r) r δ) y ea) v at px
  change HasDerivAt (fun l => F (x l)) (fderivWithin ℝ F (closedStrip (-r) r δ) y ea) v at pf
  rw [(der y hy).1] at px
  rw [(der y hy).2] at pf
  let projection : Q →L[ℝ] State := ContinuousLinearMap.fst ℝ State _
  exact ⟨px,readSpacing.hasFDerivAt.comp_hasDerivAt v pf,
    readSpacing.hasFDerivAt.comp_hasDerivAt v
      ((ContinuousLinearMap.apply ℝ Q ea).hasFDerivAt.comp_hasDerivAt v pg),
    projection.hasFDerivAt.comp_hasDerivAt v pf⟩

#print axioms strip_profile
#print axioms strip_letters
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Zoom
end

