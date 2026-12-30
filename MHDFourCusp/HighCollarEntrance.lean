import MHDFourCusp.HighPlaneExteriorPhysical
import MHDFourCusp.DifferenceJets

/-! Uniform physical entrance jets on the actual positive-spacing
exterior. Here one uses the fixed plane solution and the actual
Cauchy comparison, not a hypothesized exterior solution. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Chain Filter Set Topology
open MHD MHD.PlaneEquations MHD.Pressure Regional
open MHD.PressureWord (jet step jet_cons jet_congr jet_zero)
open MHD.CartesianEnergy (spaceJet)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
local notation "Σ₀" => Sample i ρ L B
variable {j : ℝ}
local notation "Σₑ" => Exterior (i := i) (ρ := ρ) (L := L) (B := B) j
local notation "fₑ" => comap (Subtype.val : Σₑ → Σ₀) (Sample.incoming i ρ L B)

theorem oldGraph_proj (c : Σ₀) : oldGraph c (original c) = planeProj c.z := by
  rw [oldGraph_point]
  exact (planeProj_event _ _ _).symm

theorem step_plane (f : PlaneEquations.Field) {z : PressureWord.Point}
    (hf : ContDiffAt ℝ ∞ f (planeProj z)) (k : Fin 3) :
    step (some k) (f ∘ planeProj) =ᶠ[𝓝 z]
      if k = 0 then physDx f ∘ planeProj else fun _ => 0 := by
  filter_upwards [planeProj.continuous.continuousAt.tendsto.eventually (Cusp.Entry.diff_near hf)] with y hy
  unfold step Chain.directional
  rw [fderiv_comp y hy planeProj.differentiableAt,planeProj.fderiv,
    ContinuousLinearMap.comp_apply]
  cases k using Fin.cases with
  | zero => simp [planeProj_long,physDx,axis,Chain.directional]
  | succ k => simp [planeProj_trans,Fin.succ_ne_zero]

theorem jet_plane (f : PlaneEquations.Field) {z : PressureWord.Point}
    (hf : ContDiffAt ℝ ∞ f (planeProj z)) (β : List (Fin 3)) :
    jet (β.map some) (f ∘ planeProj) z =
      if ∀ k ∈ β, k = 0 then physIter f β.length (planeProj z) else 0 := by
  induction β generalizing f with
  | nil =>
    simp only [List.map_nil,List.length_nil,List.not_mem_nil,false_implies,implies_true,if_true]
    rfl
  | cons k β ih =>
    rw [List.map_cons,jet_cons,(jet_congr (step_plane f hf k) _).self_of_nhds]
    by_cases hk : k = 0
    · rw [if_pos hk,ih (physDx f) (Cusp.Entry.dir_smooth axis true hf)]
      have he : ∀ m, physIter (physDx f) m = physIter f (m+1) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih' => simp only [physIter,ih']
      simp [hk,he]
    · simp [hk,jet_zero]

def scaledReference (c : Σ₀) (z : PressureWord.Point) := c.ε⁻¹ • (c.d.sol z - MHD.rest)

def scaledActual (c : Σ₀) (z : PressureWord.Point) := c.ε⁻¹ • (c.u.sol z - MHD.rest)

theorem exterior_reference (hj : 0 < j) {k : ℕ} (α : CartesianEnergy.Word k) :
    Uniform fₑ (fun e : Σₑ => spaceJet α (scaledReference e.val) e.val.z) := by
  let β := List.ofFn α
  have h (c : Σ₀) : scaledReference c =ᶠ[𝓝 c.z] scaledPhys c ∘ planeProj := by
    obtain ⟨_,_,he⟩ := c.h.inside c.h.time c.w c.time c.g.size.2 c.label.le c.y
    exact he.mono fun z hz => by simp [scaledReference,scaledPhys,planeLift] at hz ⊢; rw [hz]
  have he (c : Σ₀) : spaceJet α (scaledReference c) c.z =
      if ∀ l ∈ β, l = 0 then physIter (scaledPhys c) k (oldGraph c (original c)) else 0 := by
    rw [spaceJet,(jet_congr (h c) _).self_of_nhds]
    have hs := scaled_phys_smooth c
    rw [oldGraph_proj] at hs
    rw [jet_plane _ hs,oldGraph_proj]
    simp [β]
  by_cases hβ : ∀ l ∈ β, l = 0
  · apply (exterior_physical_plane hj k).congr
    exact Eventually.of_forall fun e => by dsimp only; rw [he,if_pos hβ]
  · apply (Uniform.const fₑ (0:State)).congr
    exact Eventually.of_forall fun e => by dsimp only; rw [he,if_neg hβ]

theorem exterior_actual (hj : 0 < j) {k : ℕ} (α : CartesianEnergy.Word k) :
    ∃ C > (0:ℝ), ∀ᶠ e : Σₑ in fₑ, k+3 ≤ e.val.N →
      ‖spaceJet α (scaledActual e.val) e.val.z‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := exterior_reference hj α
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h] with e he hN
  let c := e.val
  have hu : ContDiffAt ℝ ∞ (scaledActual c) c.z :=
    contDiffAt_const.smul (c.close.smooth.sub contDiffAt_const)
  have hd : ContDiffAt ℝ ∞ (scaledReference c) c.z :=
    contDiffAt_const.smul (c.plane.1.sub contDiffAt_const)
  have heq : scaledActual c - scaledReference c = fun z => c.ε⁻¹ • (c.u.sol z - c.d.sol z) := by
    funext z
    simp only [Pi.sub_apply,scaledActual,scaledReference,← smul_sub]
    abel
  have hsmall : ‖spaceJet α (scaledActual c - scaledReference c) c.z‖ ≤ 1 := by
    rw [heq,spaceJet]
    let T := c.ε⁻¹ • ContinuousLinearMap.id ℝ State
    change ‖jet ((List.ofFn α).map some) (fun z => T ((c.u.sol-c.d.sol) z)) c.z‖ ≤ 1
    have hlin := PressureWord.jet_linear (x := c.z) (f := c.u.sol-c.d.sol) (c.close.smooth.sub c.plane.1) T ((List.ofFn α).map some)
    refine (congrArg norm hlin).le.trans ?_
    change ‖c.ε⁻¹ • spaceJet α (c.u.sol-c.d.sol) c.z‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr c.pos),inv_mul_le_iff₀ c.pos,mul_one]
    exact (c.close.small k hN α).trans ((half_le_self (pow_pos c.pos _).le).trans
      (by simpa using pow_le_pow_of_le_one c.pos.le c.small (by have := c.gain; omega : 1 ≤ c.q)))
  rw [spaceJet,CartesianEnergy.JetEstimate.jet_sub hu hd] at hsmall
  have hx := norm_add_le (spaceJet α (scaledReference c) c.z)
    (spaceJet α (scaledActual c) c.z - spaceJet α (scaledReference c) c.z)
  rw [show spaceJet α (scaledReference c) c.z + (spaceJet α (scaledActual c) c.z - spaceJet α (scaledReference c) c.z) = spaceJet α (scaledActual c) c.z by abel] at hx
  exact hx.trans (add_le_add he hsmall)

end MHDFourCusp.Terminal.EntranceCell.Dilation
end

#print axioms MHDFourCusp.Terminal.EntranceCell.Dilation.exterior_actual
