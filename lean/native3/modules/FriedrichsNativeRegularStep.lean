import FriedrichsNativeInput
import FriedrichsNativeTimeShift
import FriedrichsOriginalEnergy
import FriedrichsProfileCylinder
import LocalExistence

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Cartesian Cusp.Chain Cusp.StripNorm Cusp.SimpleWave
open scoped ContDiff ENNReal
noncomputable section
set_option maxRecDepth 3400
set_option maxHeartbeats 1700000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "sw" => StripNorm.words (Fin 3) 6

/-- Native smooth restart, including the time continuity of its six-jet energy. -/
theorem native_regular_step
    {R : ℝ} (hr : 0 < R) (period : Fin 2 → ℝ) (hp : ∀ i, 0 < period i)
    (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E) (Q : E → Cusp.LocalEnergy.Form E)
    {Ω G H : Set E} (sys : Cusp.Branch.Symmetric A D Q Ω)
    (hG : IsOpen G) (hGΩ : G ⊆ Ω) (hH : IsCompact H) (hHG : H ⊆ G)
    (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (hFlat : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y)
    (C : ℝ) (hC : 0 ≤ C) :
    let ax := axes hr period hp
    let m := cylinderVolume hr period hp
    let base := f ∘ longitudinal 2
    ∃ r : ℝ, 0 < r ∧ ∃ J : Set E, IsCompact J ∧ J ⊆ G ∧ ∃ T : ℝ, 0 ≤ T ∧
      ∀ s : ℝ, ∀ g : Space 2 → E, ContDiff ℝ ∞ g → (∀ i, Function.Periodic g (ax.period i)) →
      SliceBound ax m base H g s C → ∃ W : Space 2 → E,
        Cusp.Reg.RegularStep ax (directions D) A m base J s r T g W := by
  letI : Fact (0 < period 0) := ⟨hp 0⟩
  letI : Fact (0 < period 1) := ⟨hp 1⟩
  let F := fun x : Cylinder3 (period 0) (period 1) => f x.1
  obtain ⟨hFs,hF,hFb⟩ := stationary_profile_cylinder (p := period 0) (q := period 1) f hf hFlat
  let M := ((sw).card : ℝ) * Real.sqrt C
  obtain ⟨ρ,hρ,J,hJ,hJG,T,hT,hSolve⟩ :=
    original_cylinder_energy_uniform hr period hp rfl rfl A D Q sys hG hGΩ hH hHG F hFs hF hFb M
  dsimp only
  refine ⟨ρ/4,by positivity,J,hJ,hJG,T,hT,fun s g hg hper hgb => ?_⟩
  obtain ⟨u,hu,hu₀,hUState,hULp,hUSize⟩ := native_input_of_slice_bound hr period hp f hf g hg hper H s C hC hgb
  obtain ⟨U,hS,hTrace,hState,hEq,hEn,hECont⟩ := hSolve u hu₀ hULp hUSize hUState
  obtain ⟨W,hWs,hWper,hWval,hWlaw⟩ := cylinder_solution_native_at period rfl rfl A D U hρ s hS hEq
  refine ⟨W,⟨hWs,fun i => by rw [axes_period]; exact hWper i,?_,?_,?_,?_⟩⟩
  · intro x hx
    have htx : time 2 x ∈ Icc (s-ρ/4) (s+ρ/4) := by rw [hx]; exact ⟨by linarith,by linarith⟩
    let y : Point 2 := fun j => x (some j)
    have hxy : x = nativeJoin s y := by
      funext j
      cases j with
      | none => exact hx
      | some i => rfl
    rw [hWval x htx,hx,sub_self,hTrace]
    have he := congrFun hu y
    change u (cover3 y) = g (nativeJoin s y) - f (y 0) at he
    change f (y 0) + u (cover3 y) = g x
    rw [he,← hxy,add_comm,sub_add_cancel]
  · exact hWlaw
  · intro t ht
    have ht' : t-s ∈ Icc (-ρ) ρ := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    let w := fun x => U (t-s,x) - F x
    have hwe : w ∘ cover3 = fun y => W (nativeJoin t y) - (f ∘ longitudinal 2) (nativeJoin t y) := by
      funext y
      have h := hWval (nativeJoin t y) ht
      change W (nativeJoin t y) = U (t-s,cover3 y) at h
      simp only [Function.comp_apply,h,nativeJoin_longitudinal]
      rfl
    have hden := native_density_integral_from_slice hr period hp W (f ∘ longitudinal 2)
      hWs (hf.comp (longitudinal 2).contDiff) t w hwe
    refine ⟨fun z => ?_, hden.1.mpr (hEn _ ht').1, hden.2.trans_le (hEn _ ht').2⟩
    rw [cylinder_eq_nativeJoin hr period hp, hWval _ ht]
    exact hState _ ht' _

  · have hs' : MapsTo (fun t : ℝ => t-s) (Icc (s-ρ/4) (s+ρ/4)) (Icc (-ρ) ρ) :=
      fun t ht => by
        change t-s ∈ Icc (-ρ) ρ
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hh := hECont.comp (continuous_id.sub continuous_const).continuousOn hs'
    apply hh.congr
    intro t ht
    let w := fun x => U (t-s,x) - F x
    have hwe : w ∘ cover3 = fun y => W (nativeJoin t y) - (f ∘ longitudinal 2) (nativeJoin t y) := by
      funext y
      have h := hWval (nativeJoin t y) ht
      change W (nativeJoin t y) = U (t-s,cover3 y) at h
      simp only [Function.comp_apply,h,nativeJoin_longitudinal]
      rfl
    exact (native_density_integral_from_slice hr period hp W (f ∘ longitudinal 2)
      hWs (hf.comp (longitudinal 2).contDiff) t w hwe).2

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.native_regular_step
