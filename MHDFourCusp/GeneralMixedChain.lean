import MHDFourCusp.GeneralMixedPair

/-!
# Mixed derivatives of compositions with a compact convex state range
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
variable {r : Scale S} {U V : S → Divergence.Field} {z : S → Point} {K : Set State} {N m : ℕ}
variable [NormedSpace ℝ E]

def Level (r : Scale S) (U V : S → Divergence.Field) (z : S → Point) (N m : ℕ) :=
  ∀ α : PressureWord.Word, α.count none ≤ m → α.length ≤ N →
    Pair r α.length (fun p => jet α (U p) (z p)) (fun p => jet α (V p) (z p))

private theorem count_split {ι : Type} [DecidableEq ι] {α β γ : List ι}
    (h : (β,γ) ∈ Commutator.splits 0 α) (i : ι) (b : BEq ι) [@LawfulBEq ι b] :
    @List.count _ b i β + @List.count _ b i γ = @List.count _ b i α := by
  have he (l : List ι) : @List.count _ b i l = @List.count ι instBEqOfDecidableEq i l := by
    induction l with
    | nil => rfl
    | cons x t ih =>
      rw [@List.count_cons _ b,@List.count_cons ι instBEqOfDecidableEq,ih]
      by_cases hx : x = i <;> simp [hx]
  rw [he,he,he]
  exact Commutator.count_of_split h i

theorem products {α : PressureWord.Word} {i : PressureWord.Index} {f : State → State →L[ℝ] E}
    (h : Level r U V z N m) (hm : (i::α).count none ≤ m) (hn : α.length+1 ≤ N)
    (hc : ∀ β : PressureWord.Word, β.count none ≤ α.count none → β.length ≤ α.length →
      Pair r β.length (fun p => jet β (f ∘ U p) (z p)) (fun p => jet β (f ∘ V p) (z p))) :
    Pair r (α.length+1)
      (fun p => terms 0 α (f ∘ U p) (step i (U p)) (z p))
      (fun p => terms 0 α (f ∘ V p) (step i (V p)) (z p)) := by
  refine Pair.list (Commutator.splits 0 α)
    (fun b p => jet b.1 (f ∘ U p) (z p) (jet b.2 (step i (U p)) (z p)))
    (fun b p => jet b.1 (f ∘ V p) (z p) (jet b.2 (step i (V p)) (z p))) ?_
  rintro ⟨β,γ⟩ hbg
  have hs := (Commutator.order_of_split hbg).2
  have ht : β.count none + γ.count none = α.count none := count_split hbg none inferInstance
  have hh := h (i::γ) (by rw [List.count_cons] at hm ⊢; omega) (by simp; omega)
  have g := (hc β (by omega) (by omega)).apply hh
  rw [List.length_cons,← add_assoc,hs] at g
  exact g

theorem values (hK : IsCompact K) (hc : Convex ℝ K)
    (hu : ∀ p, U p (z p) ∈ K) (hv : ∀ p, V p (z p) ∈ K)
    (h : Level r U V z N m) {f : State → E} (hf : ∀ u ∈ K, ContDiffAt ℝ ∞ f u) :
    Pair r 0 (fun p => f (U p (z p))) (fun p => f (V p (z p))) := by
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn f K from fun u hu => (hf u hu).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ f) K from fun u hu =>
      ((hf u hu).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  obtain ⟨C,hC,hval⟩ := h [] (by simp) (by simp)
  let D := max 0 B
  have hD : 0 ≤ D := le_max_left _ _
  refine ⟨max A (D*C),le_max_of_le_right (by positivity),?_⟩
  intro p
  simp only [pow_zero,mul_one]
  refine ⟨(hA _ (hu p)).trans (le_max_left _ _),(hA _ (hv p)).trans (le_max_left _ _),?_⟩
  have le := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun u hu => (hf u hu).differentiableAt (by simp))
    (fun u hu => (hB u hu).trans (le_max_right 0 B)) (hv p) (hu p)
  have e : ‖U p (z p)-V p (z p)‖ ≤ C*r.δ p := by
    simpa only [List.length_nil,pow_zero,mul_one] using (hval p).2.2
  exact (le.trans (mul_le_mul_of_nonneg_left e hD)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (r.positive p))

theorem composition (hK : IsCompact K) (hc : Convex ℝ K)
    (hu : ∀ p, U p (z p) ∈ K) (hv : ∀ p, V p (z p) ∈ K)
    (su : ∀ p, ContDiffAt ℝ ∞ (U p) (z p)) (sv : ∀ p, ContDiffAt ℝ ∞ (V p) (z p))
    (h : Level r U V z N m) {f : State → E} (hf : ∀ u ∈ K, ContDiffAt ℝ ∞ f u)
    {α : PressureWord.Word} (hm : α.count none ≤ m) (ht : α.length ≤ N) :
    Pair r α.length (fun p => jet α (f ∘ U p) (z p)) (fun p => jet α (f ∘ V p) (z p)) := by
  generalize hn : α.length = n
  induction n using Nat.strong_induction_on generalizing E α with
  | h n ih =>
    cases α with
    | nil => rw [← hn]; exact values hK hc hu hv h hf
    | cons i γ =>
      have hd (u) (hu : u ∈ K) : ContDiffAt ℝ ∞ (fderiv ℝ f) u :=
        (hf u hu).fderiv_right (by simp)
      have hm' : γ.count none ≤ m := by rw [List.count_cons] at hm; omega
      simp only [List.length_cons] at ht hn
      have hh := products (f := fderiv ℝ f) h hm ht
        (fun β hb hl => ih β.length (by omega) hd (hb.trans hm') (by omega) rfl)
      rw [← hn]
      exact hh.congr
        (fun p => (JetEstimate.chain_all (su p) (hf _ (hu p))).symm)
        (fun p => (JetEstimate.chain_all (sv p) (hf _ (hv p))).symm)

end MHDFourCusp.MHD.CartesianEnergy.Mixed
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Mixed.products
#print axioms MHDFourCusp.MHD.CartesianEnergy.Mixed.values
#print axioms MHDFourCusp.MHD.CartesianEnergy.Mixed.composition
