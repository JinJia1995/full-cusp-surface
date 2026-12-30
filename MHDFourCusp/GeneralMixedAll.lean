import MHDFourCusp.GeneralMixedChain

/-!
# Transferring polynomial spatial accuracy to every mixed Cartesian word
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

def Evolution (f : Divergence.Field) (x : Point) :=
  step none f =ᶠ[𝓝 x] fun y => -(∑ i, symbol i (f y) (step (some i) f y))

theorem time_step {U : Divergence.Field} {x : Point} {α : PressureWord.Word}
    (hQ : ContDiffAt ℝ ∞ U x) (hk : U x ∈ Ω) (hs : Evolution U x) (ha : none ∈ α) :
    let γ := α.erase none
    let T := fun j => terms 0 γ (symbol j ∘ U) (step (some j) U) x
    (-(T 0 + (T 1 + T 2))) = jet α U x := by
  intro γ T
  unfold T
  unfold Evolution at hs
  have hA := fun j => symbol_smooth j hk
  have h0 := leibniz ((hA 0).comp _ hQ) (step_smooth hQ (some 0)) γ
  have h1 := leibniz ((hA 1).comp _ hQ) (step_smooth hQ (some 1)) γ
  have h2 := leibniz ((hA 2).comp _ hQ) (step_smooth hQ (some 2)) γ
  rw [← h0,← h1,← h2,← jet_add ((hA 1).comp _ hQ |>.clm_apply (step_smooth hQ _))
      ((hA 2).comp _ hQ |>.clm_apply (step_smooth hQ _)),
    ← jet_add ((hA 0).comp _ hQ |>.clm_apply (step_smooth hQ _))
      (((hA 1).comp _ hQ |>.clm_apply (step_smooth hQ _)).add
      ((hA 2).comp _ hQ |>.clm_apply (step_smooth hQ _)))]
  have hg := (jet_congr hs γ).self_of_nhds
  rw [PressureWord.restore hQ ha |>.symm,hg]
  simp only [Fin.sum_univ_three,add_assoc]
  -- linearly pull the minus sign through the ordered word
  have h := (((hA 0).comp _ hQ).clm_apply (step_smooth hQ (some 0))).add
    ((((hA 1).comp _ hQ).clm_apply (step_smooth hQ (some 1))).add
     (((hA 2).comp _ hQ).clm_apply (step_smooth hQ (some 2))))
  simpa using (jet_linear h (-ContinuousLinearMap.id ℝ State) γ).symm

theorem mixed (hK : IsCompact K) (hc : Convex ℝ K) (ho : K ⊆ Ω)
    (hu : ∀ p, U p (z p) ∈ K) (hv : ∀ p, V p (z p) ∈ K)
    (su : ∀ p, ContDiffAt ℝ ∞ (U p) (z p)) (sv : ∀ p, ContDiffAt ℝ ∞ (V p) (z p))
    (eu : ∀ p, Evolution (U p) (z p)) (ev : ∀ p, Evolution (V p) (z p))
    (hsp : ∀ α : PressureWord.Word, none ∉ α → α.length ≤ N →
      Pair r α.length (fun p => jet α (U p) (z p)) (fun p => jet α (V p) (z p))) :
    ∀ m, Level r U V z N m := by
  intro m
  induction m with
  | zero =>
    intro α hm hn
    exact hsp α (List.count_eq_zero.mp (by omega)) hn
  | succ m ih =>
    intro α hm hn
    by_cases ha : none ∈ α
    · let γ := α.erase none
      have hpos : 0 < α.length := List.length_pos_of_mem ha
      have ht : γ.count none ≤ m := by unfold γ; rw [List.count_erase_self]; omega
      have hl : γ.length+1 = α.length := by unfold γ; rw [List.length_erase_of_mem ha]; omega
      have hb (i : Fin 3) : Pair r (γ.length+1)
          (fun p => terms 0 γ (symbol i ∘ U p) (step (some i) (U p)) (z p))
          (fun p => terms 0 γ (symbol i ∘ V p) (step (some i) (V p)) (z p)) := by
        refine products ih (by simpa using ht) (hl.trans_le hn) ?_
        intro β hβ hb
        exact composition hK hc hu hv su sv ih (fun _ h => symbol_smooth i (ho h))
          (hβ.trans ht) (by omega)
      rw [← hl]
      exact ((hb 0).add ((hb 1).add (hb 2))).neg.congr
        (fun p => time_step (su p) (ho (hu p)) (eu p) ha)
        (fun p => time_step (sv p) (ho (hv p)) (ev p) ha)
    · exact hsp α ha hn

theorem uniform (h : ∀ m, Level r U V z N m) :
    ∃ C ≥ (0:ℝ), ∀ α : PressureWord.Word, α.length ≤ N → ∀ p,
      ‖jet α (U p) (z p)-jet α (V p) (z p)‖ ≤ C*(r.R p)^α.length*r.δ p := by
  let A := StripNorm.words PressureWord.Index N
  have get (α : PressureWord.Word) (ha : α ∈ A) :=
    h (α.count none) α le_rfl (StripNorm.mem_words.mp ha)
  choose f hf using fun α : ↥A => show ∃ B ≥ (0:ℝ), ∀ p,
      ‖jet α.val (U p) (z p)-jet α.val (V p) (z p)‖ ≤ B*(r.R p)^α.val.length*r.δ p from by
    obtain ⟨C,hC,g⟩ := get α.val α.property
    exact ⟨C,hC,fun p => (g p).2.2⟩
  refine ⟨∑ α : ↥A, f α,Finset.sum_nonneg fun α _ => (hf α).1,?_⟩
  intro α ha p
  let a : ↥A := ⟨α,StripNorm.mem_words.mpr ha⟩
  exact ((hf a).2 p).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := f) (fun v _ => (hf v).1)
      (Finset.mem_univ a)) (pow_nonneg (r.nonneg p) _)) (r.positive p))

end MHDFourCusp.MHD.CartesianEnergy.Mixed
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Mixed.time_step
#print axioms MHDFourCusp.MHD.CartesianEnergy.Mixed.mixed
#print axioms MHDFourCusp.MHD.CartesianEnergy.Mixed.uniform
