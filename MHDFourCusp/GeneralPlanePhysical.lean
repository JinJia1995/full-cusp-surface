import MHDFourCusp.GeneralPlaneEnvelope
import MHDFourCusp.GeneralPlaneLive

/-!
# Actual values and derivative residues on the lifted incoming rays

The endpoint belongs to the frontier of the greatest development on
every transverse copy. The material limit is the same state that fixes
the spacing rate and the nonzero coefficient of the longitudinal pole.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp FullBoundary Set Filter Topology Interaction
open FullAtlas (event)
open FullCover (Angles)
open Cartesian (time e)
open PlaneRays (Profile X)
open Regional (planeProj planeProj_event planeLift_event)
open scoped ContDiff

variable {b ε A s W L E δ r C ρ : ℝ} {φ : ℝ → State} {K V : Set State}
    {R : ℝ → ℝ} {U : Profile} {t a x : Family → ℝ} {d : Family → Localization.Profile}
    {v : Development (Cauchy.problem V (cauchyDatum b φ ε 0))}

def PlaneColumn (v : Development (Cauchy.problem V (cauchyDatum b φ ε 0)))
    (i : Family) (U : Profile) (t a x : ℝ) : Prop :=
  ∃ z ∈ oblique, ∃ q : ℝ, genuine i z*q < 0 ∧
    Tendsto (fun u => spacing (X U i) (u,a)/(t-u)) (𝓝[<] t) (𝓝 (-(genuine i z*q))) ∧
    (-(genuine i z)⁻¹) • column i z ≠ 0 ∧
    ∀ y : Angles, event t x y ∈ frontier v.dom ∧ event t x y ∉ v.dom ∧
      Tendsto (fun u => v.sol (event u (X U i (u,a)) y)) (𝓝[<] t) (𝓝 z) ∧
      Tendsto (fun u => (t-u) • fderiv ℝ v.sol (event u (X U i (u,a)) y) (e (some 0)))
        (𝓝[<] t) (𝓝 ((-(genuine i z)⁻¹) • column i z))

theorem FourPlane.physical (h : FourPlane b φ d A s W L E δ r C ε K R U t a x)
    (hs : 0 ≤ s) (lifted : PlaneLifted v R U) (i : Family) :
    PlaneColumn v i U (t i) (a i) (x i) := by
  have live := h.incoming hs i
  have miss := lifted.2.2.2.2.2.2 (h.face i).singular live
  obtain ⟨_,_,q,_,_,z,_,_,_,_,_,_,_,inc,_⟩ := (h.face i).cusp
  refine ⟨z,inc.dom,q (t i) (a i),inc.compresses,inc.spacing_rate,inc.coefficient_ne,?_⟩
  intro y
  refine ⟨(miss y).1,(miss y).2,inc.value.congr' ?_,lifted.rate live inc.coefficient y⟩
  filter_upwards [live] with u hu
  let p := event u (X U i (u,a i)) y
  have hz : PlaneFlow.Below R (planeProj p) := by unfold p; rw [planeProj_event]; exact hu
  have eq := lifted.2.2.2.2.1 (show p ∈ Cauchy.under (fun x _ => R x) from hz)
  rw [show p = event u (X U i (u,a i)) y from rfl,planeLift_event] at eq
  exact eq.symm

theorem FourPlane.lift (h : FourPlane b φ d A s W L E δ r C ε K R U t a x)
    (hs : 0 ≤ s) (hφ : PlaneProfile φ) (hb : b ∈ fields) (safe : Slab.Safe ρ)
    (he : 0 < ε) (small : SmallUntil b φ ε ρ ((L+1)/ε))
    (op : IsOpen V) (press : V ⊆ Ω) (sub : Metric.ball (General.background b) ρ ⊆ V) :
    ∃ v : Development (Cauchy.problem V (cauchyDatum b φ ε 0)), PlaneLifted v R U ∧
      ∀ i, PlaneColumn v i U (t i) (a i) (x i) := by
  have window := div_lt_div_of_pos_right (lt_add_one L) he
  have cost z hz := small R U h.patch z hz (hz.2.trans ((h.cap _).trans_lt window))
  obtain ⟨v,hv⟩ := h.patch.maximal hφ safe hb cost op press sub
  exact ⟨v,hv,h.physical hs hv⟩

theorem PlaneColumn.front {i : Family} {t a x : ℝ} (h : PlaneColumn v i U t a x) (y : Angles) :
    event t x y ∈ frontier v.dom ∧ event t x y ∉ v.dom := by
  obtain ⟨_,_,_,_,_,_,last⟩ := h
  exact ⟨(last y).1,(last y).2.1⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.FourPlane.physical
#print axioms MHDFourCusp.MHD.General.FourPlane.lift
#print axioms MHDFourCusp.MHD.General.PlaneColumn.front
