import MHDFourCusp.EntranceCurvature

/-!
# A smooth periodic label of strongest compression

Replace the pressure coordinate by the first derivative of the
spacing and invert. The second derivative at the minimizing label
makes this map nonsingular. Uniqueness then identifies the local
inverses on their overlaps.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}


namespace Reading

def replace (φ : Divergence.Scalar) (z : Space 2) := z + (φ z - label z) • db
def clear (z : Space 2) := z - label z • db

theorem replace_label (φ : Divergence.Scalar) (z : Space 2) :
    label (replace φ z) = φ z := by
  rw [replace,map_add,map_smul,PressureRows.label_b,smul_eq_mul,mul_one,add_sub_cancel]

theorem clear_smooth : ContDiff ℝ ∞ clear :=
  contDiff_id.sub (label.contDiff.smul contDiff_const)

theorem clear_event (s l : ℝ) (y : Y 2) :
    clear (event s l y) = event s 0 y := by
  rw [clear,PressureRows.label,long_event]
  unfold event db Divergence.dx
  module

theorem clear_label (z : Space 2) : label (clear z) = 0 := by
  rw [clear,map_sub,map_smul,PressureRows.label_b,smul_eq_mul,mul_one,sub_self]

theorem replace_regular {φ : Divergence.Scalar} {z : Space 2}
    (hf : ContDiffAt ℝ ∞ φ z) (hn : PressureRows.D db φ z ≠ 0) :
    ContDiffAt ℝ ∞ (replace φ) z ∧ Function.Injective (fderiv ℝ (replace φ) z) := by
  refine ⟨contDiffAt_id.add ((hf.sub label.contDiff.contDiffAt).smul contDiffAt_const),?_⟩
  have hv (v : Space 2) : fderiv ℝ (replace φ) z v =
      v + (fderiv ℝ φ z v - label v) • db := by
    have h₁ : PressureRows.HasD z v id v := ⟨differentiableAt_id,by simp [PressureRows.D]⟩
    have h₂ := PressureRows.HasD.eval (hf.differentiableAt (by simp)) v
    simpa only [smul_zero,add_zero] using (h₁.add ((h₂.sub (h₁.linear label)).smul (PressureRows.HasD.const z v db))).value
  rw [injective_iff_map_eq_zero]
  intro v h
  rw [hv] at h
  obtain ⟨a,rfl⟩ : ∃ a : ℝ, v = a • db :=
    ⟨-(fderiv ℝ φ z v - label v),by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h⟩
  have hx := congrArg PressureRows.label h
  simp only [map_add,map_smul,smul_eq_mul,PressureRows.label_b,mul_one,map_zero] at hx
  have ha : a = 0 := (mul_eq_zero.mp
    (show a * PressureRows.D db φ z = 0 by unfold PressureRows.D; linarith only [hx])).resolve_right hn
  rw [ha,zero_smul]

theorem implicit_label {φ : Divergence.Scalar} (hf : ContDiffAt ℝ ∞ φ (event s l y))
    (hz : φ (event s l y) = 0) (hn : PressureRows.D db φ (event s l y) ≠ 0) :
    ∃ a : Divergence.Scalar, ContDiffAt ℝ ∞ a (event s 0 y) ∧ a (event s 0 y) = l ∧
      ∀ᶠ z in 𝓝 (event s 0 y), φ (event (time 2 z) (a z) (FullAtlas.transverse z)) = 0 := by
  let x := event s l y
  let H := replace φ
  have he : H x = event s 0 y := by
    change replace φ (event s l y) = _
    rw [replace,hz,zero_sub,neg_smul,← sub_eq_add_neg]
    exact clear_event _ _ _
  obtain ⟨hH,hI⟩ := replace_regular hf hn
  obtain ⟨A,hA⟩ := Cusp.Branch.derivative_equiv _ hI
  have hd : HasFDerivAt H (A : Space 2 →L[ℝ] Space 2) x := by
    rw [hA]
    exact (hH.differentiableAt (by simp)).hasFDerivAt
  have h₁ : 1 ≤ (∞ : WithTop ℕ∞) := by simp
  let G := hH.toPartialHomeomorph H hd h₁
  have src : x ∈ G.source := hH.mem_toPartialHomeomorph_source hd h₁
  have tgt : event s 0 y ∈ G.target := he ▸ (show H x ∈ G.target from G.map_source src)
  have hg : ContDiffAt ℝ ∞ G.symm (event s 0 y) := he ▸
    (show ContDiffAt ℝ ∞ G.symm (H x) from hH.to_localInverse hd h₁)
  let a := fun z => label (G.symm (clear z))
  have hc := clear_smooth.contDiffAt (x := event s 0 y)
  have h₀ := clear_event s 0 y
  have hg' : ContDiffAt ℝ ∞ G.symm (clear (event s 0 y)) := by rw [h₀]; exact hg
  refine ⟨a,label.contDiff.contDiffAt.comp _ (hg'.comp _ hc),?_,?_⟩
  · unfold a
    rw [h₀,← he,show G.symm (H x) = x from G.left_inv src]
    exact long_event _ _ _
  filter_upwards [hc.continuousAt (G.open_target.mem_nhds (h₀.symm ▸ tgt))] with z hz'
  let v := G.symm (clear z)
  have hx : replace φ v = clear z := G.right_inv hz'
  have hp : φ v = 0 := (replace_label φ v).symm.trans
    ((congrArg PressureRows.label hx).trans (clear_label z))
  have hev : event (time 2 z) (a z) (FullAtlas.transverse z) = v := by
    have hh : v = clear z + label v • db := by
      rw [← hx,replace,hp,zero_sub,neg_smul,← sub_eq_add_neg,sub_add_cancel]
    conv_rhs => rw [hh]
    change event _ (label v) _ = _
    conv_rhs => lhs; rw [← event_coordinates z,clear_event]
    unfold event db Divergence.dx
    module
  rw [hev,hp]

end Reading
end MHDFourCusp.Terminal
end
