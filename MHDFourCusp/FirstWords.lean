import MHDFourCusp.PressureChain
import MHDFourCusp.FirstComplete
import MHDFourCusp.TiltedCollarFootChart

/-!
# Spatial words suffice on the horizontal disk

The regular comparison pays only for spatial derivatives. Restrict first
and evaluate the full multilinear differential on the spatial basis.
The time component never enters the sum.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
open Cusp Chain PressureEnergy Set Filter Topology Regional RegularCost
open Divergence (Field dt)
open PressureWord.Top.Joint.Fiber (atLabel)
open scoped ContDiff

variable {k : ℕ} {s B : ℝ} {x : Space} {V : Field}

private theorem unpack_axes (u : Word k) :
    unpack (some ∘ u) = (unpack u).map some := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [unpack,unpack,List.map_cons]
    exact congrArg (List.cons (some (u (Fin.last n)))) (ih (Fin.init u))

private theorem word_axes (u : Word k) :
    ∃ v : Word k, unpack (some ∘ u) = (List.ofFn v).map some := by
  rw [unpack_axes]
  generalize h : unpack u = a
  have len := length_unpack u
  rw [h] at len
  have aux {m : ℕ} (l : List (Fin 3)) (hl : l.length = m) : ∃ β : Word m, List.ofFn β = l := by
    subst m
    exact ⟨l.get,List.ofFn_get l⟩
  obtain ⟨v,hv⟩ := aux a len
  exact ⟨v,by rw [hv]⟩

theorem eval_axes (hv : ContDiffAt ℝ ∞ V (atLabel s x)) (u : Word k) :
    ∃ β : Word k, iteratedFDeriv ℝ k (V ∘ atLabel s) x
      (fun i => Pi.single (u i) (1:ℝ)) = spaceJet β V (atLabel s x) := by
  let L := Cartesian.spatial 2
  let g := fun z : Point => V (s • dt + z)
  have hg : ContDiffAt ℝ ∞ g (L x) :=
    hv.comp (L x) (f := fun z => s • dt+z) (contDiffAt_const.add contDiffAt_id)
  let A := _root_.interior {z | ContDiffAt ℝ k g z}
  have op : IsOpen A := isOpen_interior
  have mem : L x ∈ A := mem_interior_iff_mem_nhds.mpr
    ((hg.of_le (show (k : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).eventually (by simp))
  have reg : ContDiffOn ℝ k g A := fun z hz =>
    (show ContDiffAt ℝ k g z from interior_subset hz).contDiffWithinAt
  have pre := op.preimage L.continuous
  have hm : x ∈ L ⁻¹' A := mem
  have eq := L.iteratedFDerivWithin_comp_right reg op.uniqueDiffOn pre.uniqueDiffOn mem (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k pre hm,iteratedFDerivWithin_of_isOpen k op mem] at eq
  obtain ⟨β,hβ⟩ := word_axes u
  refine ⟨β,?_⟩
  change iteratedFDeriv ℝ k (g ∘ L) x _ = _
  rw [spaceJet,← hβ,PressureWord.Products.unpacked _ hv,eq]
  simp only [g,iteratedFDeriv_comp_add_left,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,L,Cartesian.spatial_single]
  rfl

theorem spatial_norm (hv : ContDiffAt ℝ ∞ V (atLabel s x)) (hB : 0 ≤ B)
    (bound : ∀ β : Word k, ‖spaceJet β V (atLabel s x)‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (V ∘ atLabel s) x‖ ≤ 3^k*B := by
  classical
  let A := iteratedFDeriv ℝ k (V ∘ atLabel s) x
  let e := fun i : Fin 3 => (Pi.single i (1:ℝ) : Space)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have he (i : Fin k) : (∑ j : Fin 3, v i j • e j) = v i := by
    ext j
    simp [e, Finset.sum_apply, Pi.single_apply, eq_comm]
  have hex : A v = ∑ u : Word k, (∏ i, v i (u i)) • A (e ∘ u) := by
    conv_lhs => rw [show v = (fun i => ∑ j : Fin 3, v i j • e j) from funext (fun i => (he i).symm)]
    change A.toMultilinearMap (fun i => ∑ j : Fin 3, v i j • e j) = _
    rw [A.toMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun u _ => A.toMultilinearMap.map_smul_univ
      (fun i => v i (u i)) (e ∘ u)
  rw [hex]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Word k, (∏ i, ‖v i‖) * B := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_smul,norm_prod]
      obtain ⟨β,hβ⟩ := eval_axes hv u
      have fee : ‖A (e ∘ u)‖ ≤ B := (congrArg norm hβ).le.trans (bound β)
      exact mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => norm_le_pi_norm (v i) (u i))) fee (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,Word,Fintype.card_fun,
        Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      ring

end MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.spatial_norm
