import MHDFourCusp.GeneralPlaneShared
import MHDFourCusp.GeneralPlaneShape

/-!
# Principal labels on the open side of a later graph

Translate a point backwards at the background speed to the terminal
time of its own family. The two displacement bounds put this point
on the prescribed plateau. The slope inequality excludes all times
at and beyond the one realized by that family.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8100
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneFlow (Below Point Slope)
open PlaneRays (Profile Background X α)
open scoped ContDiff

theorem before_plateau {u v t y x a A W B D : ℝ} {H : ℝ → ℝ}
    (slope : Slope H) (wall : ∀ z, |z-x| ≤ W → H z ≤ t)
    (hv : |v| ≤ 2) (hw : D+A+B ≤ W) (hx : |x-v*t| ≤ B)
    (ha : |a| ≤ A) (drift : |y-(a+v*u)| ≤ D) (inside : u < H y) : u < t := by
  by_contra! h
  let z := y-v*(u-t)
  have hz : |z-x| ≤ W := by
    rw [show z-x = (y-(a+v*u))+a-(x-v*t) by unfold z; ring]
    exact (abs_sub _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add drift ha)) hx).trans hw)
  have dist : |y-z| ≤ 2*(u-t) := by
    rw [show y-z = v*(u-t) by unfold z; ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr h)
  linarith only [inside,slope y z,wall z hz,dist]

theorem impact_offset {v t x T ξ a A C M : ℝ} (hv : |v| ≤ 2) (ho : |ξ| ≤ M)
    (h : |t-T| + |a-A| + |x-(v*T+ξ)| ≤ C) : |x-v*t| ≤ M+2*C := by
  have lt := mul_le_mul_of_nonneg_right hv (abs_nonneg (t-T))
  rw [← abs_mul] at lt
  rw [show x-v*t = ξ+(x-(v*T+ξ))-v*(t-T) by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [abs_add_le ξ (x-(v*T+ξ)),ho,lt,h,abs_nonneg (a-A),abs_nonneg (x-(v*T+ξ))]

variable {b ε A D W B s L E δ r C : ℝ} {φ : ℝ → State} {K : Set State}
    {R H : ℝ → ℝ} {U : Profile} {t a x : Family → ℝ} {d : Family → Localization.Profile}

theorem FourPlane.lower (h : FourPlane b φ d A s W L E δ r C ε K R U t a x)
    (hs : 0 < s) (hw : D+A+B ≤ W)
    (hv : ∀ i, |c b i| ≤ 2) (hx : ∀ i, |x i-c b i*t i| ≤ B)
    (drift : ∀ P V, Patch b φ ε P V → ∀ z, Below P z → z.1 ≤ L/ε → ∀ i,
      |z.2-(α V i z+c b i*z.1)| ≤ D)
    (valid : ∀ P V, Patch b φ ε P V → ∃ S K', Background S V b K' ∧
      ∀ z, Below P z → z.1 ≤ L/ε → Below S z)
    (slope : Slope H) (capH : ∀ y, H y ≤ L/ε)
    (wall : ∀ i y, |y-x i| ≤ W → H y ≤ t i)
    (avoid : ∀ i, H (x i) < t i) :
    ∃ m > (0:ℝ), ∀ P V, Patch b φ ε P V → ∀ z, Below P z → s ≤ z.1 →
      z.1 < H z.2 → ∀ i, |α V i z| ≤ A → m ≤ Bootstrap.J (X V) (α V) i z := by
  obtain ⟨m,hm,fee⟩ := h.separated H (Regional.slope_continuous slope) avoid
  refine ⟨m,hm,?_⟩
  intro P V patch z hz late inside i ha
  have len := inside.le.trans (capH z.2)
  have prior := before_plateau slope (wall i) (hv i) hw (hx i) ha (drift P V patch z hz len i) inside
  obtain ⟨S,K',bg,sub⟩ := valid P V patch
  have time : z.1 ∈ Ico 0 (t i) := ⟨hz.1,prior⟩
  obtain ⟨eq,sp⟩ := shared_spacing h.background bg
    (fun y => (h.patch.2.2.1 y).trans (patch.2.2.1 y).symm)
    (sub z hz len) (hs.trans_le late) ((h.face i).attained _ _ time ha)
  exact (fee i _ _ time ha (by rw [eq]; exact inside.le)).trans_eq sp

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.before_plateau
#print axioms MHDFourCusp.MHD.General.impact_offset
#print axioms MHDFourCusp.MHD.General.FourPlane.lower
