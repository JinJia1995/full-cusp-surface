import MHDFourCusp.DifferenceTame
import MHDFourCusp.CollarAllJets

/-!
# Polynomial control of pairs and their differences through products
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Mixed
open Cusp Set Filter Topology
open PressureEnergy (Point)
open PressureWord (step jet jet_cons step_smooth jet_add jet_linear jet_congr leibniz terms)
open scoped ContDiff
variable {S E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- One polynomial scale per derivative and a separate accuracy scale.
Both may vary across the family of comparisons. -/
structure Scale (S : Type) where
  R : S → ℝ
  δ : S → ℝ
  nonneg : ∀ p, 0 ≤ R p
  positive : ∀ p, 0 ≤ δ p

def Pair (r : Scale S) (n : ℕ) (u v : S → E) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ p, ‖u p‖ ≤ C*(r.R p)^n ∧ ‖v p‖ ≤ C*(r.R p)^n ∧
    ‖u p-v p‖ ≤ C*(r.R p)^n*r.δ p

namespace Pair
variable {r : Scale S} {a b n : ℕ} {u v x y : S → E}

theorem congr (h : Pair r n u v) (hx : ∀ p, u p = x p) (hy : ∀ p, v p = y p) :
    Pair r n x y := by rwa [← funext hx,← funext hy]

theorem neg (h : Pair r n u v) : Pair r n (fun p => -u p) (fun p => -v p) := by
  simpa only [Pair,neg_sub_neg,norm_neg,norm_sub_rev (v _) (u _)] using h

theorem add (h : Pair r n u v) (g : Pair r n x y) :
    Pair r n (fun p => u p+x p) (fun p => v p+y p) := by
  obtain ⟨C,hC,f⟩ := h
  obtain ⟨D,hD,g⟩ := g
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro p
  rw [add_mul,add_mul,add_sub_add_comm]
  exact ⟨(norm_add_le _ _).trans (add_le_add (f p).1 (g p).1),
    (norm_add_le _ _).trans (add_le_add (f p).2.1 (g p).2.1),
    (norm_add_le _ _).trans (add_le_add (f p).2.2 (g p).2.2)⟩

theorem apply [NormedSpace ℝ E] [NormedSpace ℝ F] {f g : S → E →L[ℝ] F}
    (h : Pair r a f g) (k : Pair r b u v) :
    Pair r (a+b) (fun p => f p (u p)) (fun p => g p (v p)) := by
  obtain ⟨A,hA,high⟩ := h
  obtain ⟨B,hB,low⟩ := k
  refine ⟨A*B+A*B,by positivity,?_⟩
  intro p
  have hr := r.nonneg p
  have up : A*(r.R p)^a * (B*(r.R p)^b) ≤ (A*B+A*B)*(r.R p)^(a+b) := by
    rw [pow_add,mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨((f p).le_opNorm _).trans ((mul_le_mul (high p).1 (low p).1
    (norm_nonneg _) (by positivity)).trans up),
    ((g p).le_opNorm _).trans ((mul_le_mul (high p).2.1 (low p).2.1
      (norm_nonneg _) (by positivity)).trans up),?_⟩
  have hd := r.positive p
  have hf := ((f p-g p).le_opNorm (u p)).trans (mul_le_mul (high p).2.2 (low p).1
    (norm_nonneg _) (by positivity))
  have hg := ((g p).le_opNorm (u p-v p)).trans (mul_le_mul (high p).2.1 (low p).2.2
    (norm_nonneg _) (by positivity))
  rw [show f p (u p) - g p (v p) = (f p-g p) (u p) + g p (u p-v p) by
    rw [ContinuousLinearMap.sub_apply,map_sub]; abel]
  refine (norm_add_le _ _).trans ((add_le_add hf hg).trans_eq ?_)
  rw [pow_add]
  ring

theorem list {I : Type} (l : List I) (f g : I → S → E)
    (h : ∀ i ∈ l, Pair r n (f i) (g i)) :
    Pair r n (fun p => (l.map fun i => f i p).sum) (fun p => (l.map fun i => g i p).sum) := by
  induction l with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons i l ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (h i (List.mem_cons_self ..)).add (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

end Pair

end MHDFourCusp.MHD.CartesianEnergy.Mixed
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Mixed.Pair.apply
#print axioms MHDFourCusp.MHD.CartesianEnergy.Mixed.Pair.list
