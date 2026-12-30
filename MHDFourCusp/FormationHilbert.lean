import MHDFourCusp.FormationMagnetic
import MHDFourCusp.FormationTests

/-!
# Compatible Sobolev space on the physical cylinder

The graph of the weak derivatives is closed in the Hilbert direct
sum. The magnetic equation cuts out a closed linear subspace of that
graph. The zeroth component determines a point uniquely. Thus the
initial ball has no independent derivative data.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev

open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open scoped ContDiff InnerProductSpace

variable {N : ℕ} {J : Jets} {ψ : Space → ℝ}

def relation (N : ℕ) (α : List (Fin 3)) (j : Fin 3)
    (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) : Block N →L[ℝ] State :=
  (test hc.continuous hk).comp (read N (α++[j])) +
  (test ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hk.fderiv_apply ℝ (spatialAxis j))).comp (read N α)

theorem relation_iff (X : Block N) : Weak N (words X) ↔
    ∀ α : List (Fin 3), α.length < N → ∀ (j : Fin 3) (ψ : Space → ℝ)
      (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ), relation N α j hc hk X = 0 :=
  Iff.rfl

def compatible (N : ℕ) : Submodule ℝ (Block N) where
  carrier := {X | Weak N (words X) ∧ Solenoidal (words X)}
  zero_mem' := by
    exact ⟨(relation_iff _).mpr (fun _ _ _ _ _ _ => map_zero _),
      (magnetic_iff _).mpr (map_zero _)⟩
  add_mem' := by
    rintro X Y ⟨hx,dx⟩ ⟨hy,dy⟩
    constructor
    · apply (relation_iff _).mpr
      intro α hα j ψ hc hk
      rw [map_add,(relation_iff _).mp hx α hα j ψ hc hk,
        (relation_iff _).mp hy α hα j ψ hc hk,add_zero]
    · rw [magnetic_iff,map_add,(magnetic_iff _).mp dx,(magnetic_iff _).mp dy,add_zero]
  smul_mem' := by
    rintro c X ⟨hx,dx⟩
    constructor
    · apply (relation_iff _).mpr
      intro α hα j ψ hc hk
      rw [map_smul,(relation_iff _).mp hx α hα j ψ hc hk,smul_zero]
    · rw [magnetic_iff,map_smul,(magnetic_iff _).mp dx,smul_zero]

theorem weak_closed (N : ℕ) : IsClosed {X : Block N | Weak N (words X)} := by
  simp_rw [relation_iff,setOf_forall]
  refine isClosed_iInter fun α => isClosed_iInter fun _ =>
    isClosed_iInter fun j => isClosed_iInter fun ψ =>
    isClosed_iInter fun hc => isClosed_iInter fun hk => ?_
  exact isClosed_eq (relation N α j hc hk).continuous continuous_const

theorem compatible_closed (N : ℕ) : IsClosed (compatible N : Set (Block N)) := by
  have hs : IsClosed {X : Block N | Solenoidal (words X)} := by
    simp_rw [magnetic_iff]
    exact isClosed_eq (magnetic N).continuous continuous_const
  exact (weak_closed N).inter hs

abbrev H (N : ℕ) := ↥(compatible N)

theorem block_complete (N : ℕ) : CompleteSpace (Block N) := by
  let e : Block N ≃ᵤ (Orders N → Mode) :=
    ⟨WithLp.equiv 2 (Orders N → Mode),PiLp.uniformContinuous_equiv 2 (fun _ => Mode),
      PiLp.uniformContinuous_equiv_symm 2 (fun _ => Mode)⟩
  letI : CompleteSpace Mode := Lp.instCompleteSpace
  exact e.completeSpace_iff.mpr inferInstance

instance (N : ℕ) : CompleteSpace (H N) := by
  letI := block_complete N
  exact (compatible_closed N).completeSpace_coe

def embed (N : ℕ) : H N →L[ℝ] Mode :=
  (read N []).comp (compatible N).subtypeL

theorem embed_injective (N : ℕ) : Function.Injective (embed N) := by
  intro X Y he
  have eq := Weak.unique X.property.1 Y.property.1
    (EventuallyEq.of_eq (congrArg lift he))
  apply Subtype.ext
  rw [← collect_words X.val,← collect_words Y.val]
  ext i : 1
  exact eq (List.ofFn i.2) (by rw [List.length_ofFn]; exact Nat.le_of_lt_succ i.1.isLt)

def pack (h : 1 ≤ N) (hw : Weak N J) (hd : Solenoidal J) : H N :=
  ⟨collect N J,hw.collect,hd.collect h⟩

theorem pack_norm (h : 1 ≤ N) (hw : Weak N J) (hd : Solenoidal J) :
    ‖pack h hw hd‖^2 = sizeSq N J := collect_norm J N

theorem pack_embed (h : 1 ≤ N) (hw : Weak N J) (hd : Solenoidal J) :
    embed N (pack h hw hd) = J [] := words_collect J (by simp)

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.compatible_closed
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.embed_injective
