import MHDFourCusp.CollarRoofGlue
import FullCuspLocalBox

/-! Domain-of-dependence comparison above a positive entrance time.
The shrinking Cartesian box fits below the old roof, and inside
the interval where cutoff and original data agree. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.CollarRoof
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary Set Filter
open MHD MHD.CartesianEnergy
open scoped ContDiff Topology
variable {ε : ℝ} {ξ : PressureEnergy.Space → State}
local notation "P" => perturbedProblem ε ξ

theorem common_exterior_ball :
    ∃ K, Ball K ∧ ∀ ε (ξ : PressureEnergy.Space → State),
      SpeedBound (perturbedProblem ε ξ) MHD.metric (Metric.closedBall rest K) (7/4) := by
  obtain ⟨K,hK,ho,hs⟩ := ConeSpeed.closed_ball_speed ConeSpeed.speed_margin
  have hS (ε : ℝ) (ξ : PressureEnergy.Space → State) :
      SpeedBound (perturbedProblem ε ξ) MHD.metric (Metric.closedBall rest K) (7/4) :=
    ConeSpeed.common_bound ho hs (Cauchy.initial ε (asDatum ξ))
  refine ⟨K,⟨hK,fun u hu => ⟨(ho hu).1,(hs u hu 0).le⟩,ho,?_⟩,hS⟩
  intro ε ξ u hu w hw
  exact contains_propagation (Q := perturbedProblem ε ξ)
    (symmetric_on domain_open (Subset.refl Ω)) (fun _ hz => (ho hz).1)
    (by norm_num : (1:ℝ) ≤ 7/4) (hS ε ξ) u hu hw


theorem compare_overlap {R : ℝ → ℝ}
    (hSlope : ∀ x y, R x-R y ≤ |x-y|/2)
    {s c r H : ℝ} (hs : 0 < s) (u : Development P) (v : Divergence.Field)
    (hold : Cauchy.under (longRoof R) ⊆ u.dom)
    {W : Set State} (hOld : MapsTo u.sol (Cauchy.under (longRoof R)) W)
    (hSpeed : SpeedBound P MHD.metric W (7/4))
    (hNew : ∀ z : Space 2, time 2 z ∈ Ico s (s+H) → |longitudinal 2 z-c| < r →
      v z ∈ (P).Ω ∧ ContDiffAt ℝ 1 v z ∧ equation (P).A (P).D v z)
    (htrace : ∀ z : Space 2, time 2 z = s → |longitudinal 2 z-c| < r → v z = u.sol z) :
    EqOn v u.sol (patchZone s c r H ∩ Cauchy.under (longRoof R)) := by
  intro p hp
  let ν : ℝ := 7/4
  let a := time 2 p-s
  let x := longitudinal 2 p
  have ha : 0 < a := sub_pos.mpr hp.1.1
  obtain ⟨η,hη,hηroof,hηside,hH⟩ := compare_margin hp.1.1 hp.2.2 hp.1.2
  change η ≤ R x-time 2 p at hηroof
  change ν*a+η < r-|x-c| at hηside
  let p' := FullRestart.translation (-s) p
  let π := FullAtlas.Overlap.π (n := 2)
  let l : Strip.Point 2 := fun j => π j p'-(ν*a+η)
  let r' : Strip.Point 2 := fun j => π j p'+(ν*a+η)
  have ht : time 2 p' = a := by simp [p',a,sub_eq_add_neg]
  have hp' : FullRestart.translation s p' = p := by
    unfold p' FullRestart.translation
    rw [add_assoc,← add_smul,neg_add_cancel,zero_smul,add_zero]
  have hLong (k : ℝ) (z : Space 2) : longitudinal 2 (FullRestart.translation k z) = longitudinal 2 z := by
    simp [FullRestart.translation,Cartesian.longitudinal,e]
  have hx : π 0 p' = x := hLong (-s) p
  have inside (j : Fin 3) : l j+ν*time 2 p' < π j p' ∧ π j p' < r' j-ν*time 2 p' := by
    dsimp only [l,r']
    rw [ht]
    constructor <;> linarith only [hη]
  have hsymmetric : Branch.Symmetric (P).A (P).D MHD.metric (P).Ω :=
    MHD.symmetric_on domain_open (Subset.refl Ω)
  have hcmp := FullRestart.slab_compare (Q := P) (ν := ν) (p := p') (U := u.sol ∘ FullRestart.translation s)
    (V := v ∘ FullRestart.translation s) hsymmetric (by norm_num [ν]) hSpeed
    (by rwa [ht]) inside
  have compare := hcmp (by
    intro y hy
    let z := FullRestart.translation s y
    let t := time 2 y
    have htime : time 2 z = t+s := FullRestart.time_shift y s
    have ht0 : t ∈ Icc 0 a := by simpa only [ht] using hy.1
    have hta : t ≤ time 2 p-s := ht0.2
    have coord : |longitudinal 2 z-x| ≤ ν*(a-t)+η := by
      have hy0 := hy.2 0
      change l 0+ν*t ≤ π 0 y ∧ π 0 y ≤ r' 0-ν*t at hy0
      dsimp only [l,r'] at hy0
      rw [hx] at hy0
      rw [hLong,show longitudinal 2 y = π 0 y from rfl,abs_le]
      constructor <;> linarith only [hy0.1,hy0.2]
    have hdist : |longitudinal 2 z-c| < r := by
      have htri := abs_sub_le (longitudinal 2 z) x c
      have hν : 0 ≤ ν := by norm_num [ν]
      linarith only [htri,coord,mul_nonneg hν ht0.1,hηside]
    have hi : z ∈ Cauchy.under (longRoof R) := by
      refine ⟨by linarith only [htime,ht0.1,hs],?_⟩
      change time 2 z < R (longitudinal 2 z)
      apply backwards_below_margin hSlope (show ν ≤ 2 by norm_num [ν])
        (by linarith only [htime,hta]) (η := η) ?_ hηroof hp.2.2
      rw [abs_sub_comm,htime]
      convert coord using 2 <;> dsimp [a] <;> ring
    have hz : z ∈ u.dom := hold hi
    have htpos : 0 < time 2 z := by linarith only [htime,ht0.1,hs]
    have hsU : ContDiffAt ℝ 1 u.sol z :=
      (u.smooth z hz).contDiffAt (world_nhds htpos)
    have hv := hNew z ⟨by linarith only [htime,ht0.1],by linarith only [htime,hta,hH]⟩ hdist
    have hTr : ContDiffAt ℝ 1 (FullRestart.translation s) y := contDiffAt_id.add contDiffAt_const
    refine ⟨hOld hi,u.safe hz,hv.1,hsU.comp y hTr,hv.2.1.comp y hTr,
      FullRestart.shift_equation hsU (u.solves z hz htpos),FullRestart.shift_equation hv.2.1 hv.2.2,?_⟩
    intro hy
    exact (htrace z (by simp [htime,t,hy]) hdist).symm)
  simpa only [Function.comp_apply,hp'] using compare.symm

theorem zone_in_rectangle {s c r H : ℝ} {z : Space 2} (hz : z ∈ patchZone s c r H) :
    time 2 z ∈ Ico s (s+H) ∧ |longitudinal 2 z-c| < r := by
  have h₀ := hz.1
  have h₁ := hz.2
  change time 2 z < s+min H ((r-|longitudinal 2 z-c|)/2) at h₁
  refine ⟨⟨h₀.le,h₁.trans_le (add_le_add_left (min_le_left _ _) _)⟩,?_⟩
  have hh := add_le_add_left (min_le_right H ((r-|longitudinal 2 z-c|)/2)) s
  linarith only [h₀,h₁,hh]

theorem greatest_germ_of_exterior {R : ℝ → ℝ} (hR : ∀ x, 0 < R x)
    (hSlope : ∀ x y, R x-R y ≤ |x-y|/2)
    {s c r H : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hslab : ∀ x, |x-c| ≤ r → s < R x)
    (u : Development P) (hu : Greatest u) (v : Divergence.Field)
    (hold : Cauchy.under (longRoof R) ⊆ u.dom)
    {K : ℝ} (ball : Ball K)
    (hOldBall : MapsTo u.sol (Cauchy.under (longRoof R)) (Metric.closedBall rest K))
    (hSpeed : SpeedBound P MHD.metric (Metric.closedBall rest K) (7/4))
    (hNew : ∀ z : Space 2, time 2 z ∈ Ico s (s+H) → |longitudinal 2 z-c| < r →
      v z ∈ Metric.closedBall rest K ∧ ContDiffAt ℝ 1 v z ∧ equation (P).A (P).D v z)
    (hPer : ∀ j z, z ∈ patchZone s c r H → v (z+(P).period j • e (some j.succ)) = v z)
    (htrace : ∀ z : Space 2, time 2 z = s → |longitudinal 2 z-c| < r → v z = u.sol z) :
    ∀ p ∈ patchZone s c r H, p ∈ u.dom ∧ u.sol =ᶠ[𝓝 p] v := by
  have eq := compare_overlap hSlope hs u v hold hOldBall hSpeed (fun z ht hx =>
    let h := hNew z ht hx
    ⟨(ball.safe _ h.1).1,h.2⟩) htrace
  obtain ⟨d,hD,hEq⟩ := glue_development hR hSlope hr hslab u v hold ball hOldBall
    (fun z hz => let h := zone_in_rectangle hz; (hNew z h.1 h.2).1)
    (fun z hz => let h := zone_in_rectangle hz; (hNew z h.1 h.2).2) hPer eq
  have sub : patchZone s c r H ⊆ d.dom := by
    rw [hD]
    intro p hp
    exact ⟨(hs.trans hp.1).le,hp.2.trans_le (le_max_right _ _)⟩
  intro p hp
  refine ⟨(hu d).1 (sub hp),?_⟩
  filter_upwards [(patchZone_open s c r H).mem_nhds hp] with z hz
  exact ((hu d).2 (sub hz)).trans (hEq ⟨sub hz,hz⟩)

end MHDFourCusp.CollarRoof

#print axioms MHDFourCusp.CollarRoof.compare_overlap

#print axioms MHDFourCusp.CollarRoof.greatest_germ_of_exterior
