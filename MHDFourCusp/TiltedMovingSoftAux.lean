import MHDFourCusp.TiltedMovingSoftBack
import MHDFourCusp.TiltedMovingSoftPrimal
import MHDFourCusp.TiltedMovingSoftGeomDiv
import MHDFourCusp.TiltedJointCompanion

/-!
# The entire auxiliary current in the lower-order energy
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff

def absoluteGeom (k : Cut) (w : ℝ) (x : Point) :=
  ∑ α ∈ Hierarchy.positive k.N, w^(2*power α) * |totalDiv (k.geomFlux α) x|

theorem Core.reduced_aux {k : Cut} {x : Point} {m w ε M L c P A B K C : ℝ}
    (h : k.Core x m ε M L c P A B K C) (hg : k.Germs x) (hw : 0 < w) :
    work (Hierarchy.lower k.N) k.auxFlux w x ≤ k.valueWork w x + k.absoluteGeom w x := by
  unfold valueWork absoluteGeom work
  rw [← Finset.sum_add_distrib]
  have sub : Hierarchy.lower k.N ⊆ Hierarchy.positive k.N := Finset.subset_union_left
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
  rotate_left
  · intro α _ _
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg hw.le _) (abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg hw.le _) (abs_nonneg _))
  exact Finset.sum_le_sum fun α _ => by
    rw [h.split_aux hg α,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hw.le _))
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hw.le _))

private theorem centered_prices {ε m S V G a b c d : ℝ}
    (hm : 0 < m) (he : 0 < ε) (he₁ : ε ≤ 1)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hv : V ≤ a*ε^19 * m ^ (-(9:ℝ)/10) * S^2)
    (hg : G ≤ (b*ε^5 + c*ε^13 + d*ε^31) * m ^ (-(9:ℝ)/10) * S^2) :
    V + G ≤ (a + (b + c + d))*ε^5 * m ^ (-(9:ℝ)/10) * S^2 := by
  have h₁ : ε^19 ≤ ε^5 := pow_le_pow_of_le_one he.le he₁ (by decide)
  have h₂ : ε^13 ≤ ε^5 := pow_le_pow_of_le_one he.le he₁ (by decide)
  have h₃ : ε^31 ≤ ε^5 := pow_le_pow_of_le_one he.le he₁ (by decide)
  refine (add_le_add hv hg).trans ?_
  rw [← add_mul,← add_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg hm.le _)) (sq_nonneg _)
  simp only [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hc))
      (mul_le_mul_of_nonneg_left h₃ hd))

theorem auxiliary_family (w : RowBounds) (N : ℕ) (M L P H : ℝ)
    (t : Point →L[ℝ] ℝ) (Ξ : ClockProfiles) (X : Set Point)
    (hN : 0 < N) (hU : 1 ≤ w.low) (hH : 0 ≤ H)
    (hK : IsCompact w.region) (hΩ : ∀ z ∈ w.region, z.1 ∈ Ω)
    (hTest : StripNorm.UniformTest (symbols w.e) Top.form w.region M L)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hX : IsCompact X) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ ψ, Ξ.Mem ψ → (∀ z, D dt ψ z = 0) → (∀ z, D db ψ z = 0) →
    ∀ (k : Cut) (x : Point) (m u ε A : ℝ),
      k.N = N → k.t = t → k.g = lowerLapse ψ ε →
      x ∈ X → 1/2 ≤ k.g x → m ≤ 2*H*ε^50 → m ≤ u → u ≤ 1 →
      (k.row w x m ε M L P A).Regular → k.LowAt x u ε w.low →
      k.valueWork u x + k.absoluteGeom u x ≤
        C*ε^5 * m ^ (-(9:ℝ)/10) * (plainSize k.q k.F ε N u x)^2 := by
  obtain ⟨V,hV,hvalue⟩ := primal_paid_family_at w.e w.region N w.low Ξ X hN hU hK
    hTest.regular hX
  obtain ⟨U,C,T,hU',hC,hT,hgeom⟩ := geometry_divergence_family_at w.e w.region M L w.low P
    (w.spacing^2/2) N t Ξ X hN hU hK hΩ hTest ht hb hy hX
  refine ⟨V*(2*H)^((2:ℝ)/5) + (U*(2*H)^((1:ℝ)/10) +
    C*(2*H)^((2:ℝ)/5) + T*(2*H)^((3:ℝ)/5)),by positivity,?_⟩
  intro ψ hmem h₀ hb₀
  have hvalue := hvalue ψ hmem h₀
  have hgeom := hgeom ψ hmem h₀ hb₀
  rintro ⟨q,t',d₀,g,χ,ν,n⟩ x r u ε A hn ht' hg hx hl hcap hru hu h hlow
  change n = N at hn
  change t' = t at ht'
  change g = lowerLapse ψ ε at hg
  subst n t' g
  let k : Cut := ⟨q,t,d₀,lowerLapse ψ ε,χ,ν,N⟩
  have hl' : -(1/2:ℝ) ≤ ε * ψ x := by
    change 1/2 ≤ 1 + ε * ψ x at hl
    linarith only [hl]
  have hr : 0 < r := h.lower
  have hv := hvalue q t d₀ x r u ε hx hl' ⟨hr.trans_le hru,hu⟩ h.lower h.min
    h.spacing h.amp h.amp_le h.units ht (hy 0) h.smooth h.center hlow
  have hg := hgeom q d₀ x r u ε hx hl' h.tilt h.lower hru hu h.min
    h.spacing h.amp h.amp_le h.units h.smooth h.center h.normalized h.physical
    (geometry_dJ_of_regular _ h) hlow
  exact centered_prices (m:=r) (ε:=ε) (S:=plainSize q k.F ε N u x)
    (a:=V*(2*H)^((2:ℝ)/5)) (b:=U*(2*H)^((1:ℝ)/10))
    (c:=C*(2*H)^((2:ℝ)/5)) (d:=T*(2*H)^((3:ℝ)/5))
    hr h.amp h.amp_le (by positivity) (by positivity) (by positivity)
    (hv.2 H hH hcap) (hg.2 H hH hcap)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.reduced_aux
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.auxiliary_family
