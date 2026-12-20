import FriedrichsCylinderRemainderValue
import FriedrichsCylinderFluxIntegral
import RegEquation

namespace Cusp.LocalConstruction
open Set Filter Strip Cusp.Chain Cusp.Reg
open scoped ContDiff Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "d" => (fun j : Option (Fin 3) => Option.elim j ((1,0) : ℝ × Point 2)
  (fun i => (0,ax i)))

theorem lifted_mixed_slice
    (g : ℝ × Point 2 → E) (hg : ContDiff ℝ ∞ g) (t : ℝ) (α : List (Fin 3)) :
    (fun y => mixed d (α.map some) g (t,y)) =
    mixed ax α (fun y => g (t,y)) := by
  induction α generalizing g with
  | nil => rfl
  | cons j α ih =>
    rw [List.map_cons,mixed_cons,mixed_cons,ih (directional d (some j) g) (Cusp.Embedding.mixed_smooth d [some j] hg)]
    have he : (fun y => directional d (some j) g (t,y)) =
        directional ax j (fun y => g (t,y)) := by
      funext y
      let i := fun z : Point 2 => (t,z)
      have hi : HasFDerivAt i (ContinuousLinearMap.inr ℝ ℝ (Point 2)) y := by
        simpa only [ContinuousLinearMap.inr] using (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
      change fderiv ℝ g (t,y) (0,ax j) = fderiv ℝ (g ∘ i) y (ax j)
      rw [((hg.differentiable (by simp) (t,y)).hasFDerivAt.comp y hi).fderiv]
      rfl
    rw [he]

theorem lifted_mixed_time
    (g : ℝ × Point 2 → E) (hg : ContDiff ℝ ∞ g) (t : ℝ) (y : Point 2)
    (α : List (Fin 3)) :
    HasDerivAt (fun r => mixed ax α (fun z => g (r,z)) y)
      (directional d none (mixed d (α.map some) g) (t,y)) t := by
  simp_rw [← lifted_mixed_slice g hg]
  exact ((Cusp.Embedding.mixed_smooth d (α.map some) hg).differentiable (by simp)
    (t,y)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

/-- Differentiate the actual equation in all the slots of a spatial word.
The only order-seven derivative of the evolving perturbation remains in
the symmetric transport term. -/
theorem exact_cylinder_commuted
    (I : Set ℝ) (hI : IsOpen I)
    (U : ℝ × Cylinder3 p q → E) (f : Cylinder3 p q → E)
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (hg : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => U (z.1,cover3 z.2)))
    (hEq : ∀ z : ℝ × Point 2, z.1 ∈ I →
      let g := fun z : ℝ × Point 2 => U (z.1,cover3 z.2)
      directional d none g z + ∑ j, A j (g z) (directional d (some j) g z) = 0)
    (t : ℝ) (ht : t ∈ I) (x : Cylinder3 p q) (α : List (Fin 3)) :
    let V := fun x => U (t,x)
    let w := fun r x => U (r,x) - f x
    let R := -∑ j, (cylinderTransportRemainder j α (A j) V x +
      A j (V x) (cylinderJet ax (j::α) f x))
    HasDerivAt (fun r => cylinderJet ax α (w r) x)
      (R - ∑ j, A j (V x) (cylinderJet ax (j::α) (w t) x)) t := by
  let g := fun z : ℝ × Point 2 => U (z.1,cover3 z.2)
  obtain ⟨y,rfl⟩ := cover3_surjective x
  let G := fun z : ℝ × Point 2 => f (cover3 z.2)
  have hG : ContDiff ℝ ∞ G := hf.comp contDiff_snd
  have h₀ := lifted_mixed_time g hg t y α
  have hh := h₀.sub_const (cylinderJet ax α f (cover3 y))
  have hsol : Solves d none some A g (t,y) := by
    have hn : ∀ᶠ z : ℝ × Point 2 in 𝓝 (t,y), z.1 ∈ I :=
      continuous_fst.continuousAt (hI.mem_nhds ht)
    exact hn.mono hEq
  have hcom := Cusp.Reg.commuted (α.map some) hg
    (fun j => (hA j).contDiffAt) hsol
  let V := fun x => U (t,x)
  let v := fun x => U (t,x) - f x
  have hv (r : ℝ) : ContDiff ℝ ∞ ((fun x => U (r,x)) ∘ cover3) :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hmix (r : ℝ) (β : List (Fin 3)) :
      cylinderJet ax β (fun x => U (r,x) - f x) (cover3 y) =
      cylinderJet ax β (fun x => U (r,x)) (cover3 y) - cylinderJet ax β f (cover3 y) := by
    simp only [cylinderJet_cover3]
    exact congrFun (Cusp.Chain.mixed_sub ax β (hv r) hf) y
  have he (j : Fin 3) :
      mixed d (α.map some) (fun z => A j (g z) (directional d (some j) g z)) (t,y) =
      cylinderTransportRemainder j α (A j) V (cover3 y) +
        A j (V (cover3 y)) (cylinderJet ax (j::α) V (cover3 y)) := by
    rw [show mixed d (α.map some) (fun z => A j (g z) (directional d (some j) g z)) (t,y) =
        mixed ax α (fun z => A j (g (t,z)) (directional d (some j) g (t,z))) y from
      congrFun (lifted_mixed_slice _ ((hA j).comp hg |>.clm_apply
        (Cusp.Embedding.mixed_smooth d [some j] hg)) t α) y]
    unfold cylinderTransportRemainder
    rw [sub_add_cancel,cylinderJet_cover3]
    congr 1
    funext z
    have hz := congrFun (lifted_mixed_slice g hg t [j]) z
    change _ = A j (g (t,z)) (cylinderJet ax [j] V (cover3 z))
    rw [cylinderJet_cover3]
    exact congrArg (A j (g (t,z))) hz
  change directional d none (mixed d (α.map some) g) (t,y) +
    ∑ j, mixed d (α.map some) (fun z => A j (g z) (directional d (some j) g z)) (t,y) = 0 at hcom
  simp only [he] at hcom
  dsimp only
  simp_rw [hmix,map_sub]
  have hder :
      directional d none (mixed d (List.map some α) g) (t, y) =
        -(∑ j, (cylinderTransportRemainder j α (A j) V (cover3 y) +
          A j (V (cover3 y)) (cylinderJet ax (j::α) f (cover3 y)))) -
          ∑ j, A j (V (cover3 y)) (cylinderJet ax (j::α) V (cover3 y) - cylinderJet ax (j::α) f (cover3 y)) := by
    simp only [map_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hcom ⊢
    calc
      _ = -(∑ j, cylinderTransportRemainder j α (A j) V (cover3 y)) -
        ∑ j, A j (V (cover3 y)) (cylinderJet ax (j::α) V (cover3 y)) := by
        rw [sub_eq_add_neg, ← neg_add]
        exact eq_neg_of_add_eq_zero_left hcom
      _ = _ := by abel
  simpa only [← map_sub, hder, cylinderJet_cover3, V] using hh

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.exact_cylinder_commuted
