import FriedrichsSliceTransportLp
import FriedrichsActualSourceValue
import FriedrichsSmoothedAllJets

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Reg
open scoped NNReal ContDiff ENNReal
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinderJet_add (α : List (Fin 3)) (f g : Cylinder3 p q → E)
    (hf : ContDiff ℝ ∞ (f ∘ cover3)) (hg : ContDiff ℝ ∞ (g ∘ cover3))
    (x : Cylinder3 p q) :
    cylinderJet ax α (fun y => f y + g y) x = cylinderJet ax α f x + cylinderJet ax α g x :=
  mixed_add_local ax α hf.contDiffAt hg.contDiffAt

theorem repoTransportSource_memLp
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (hFL : ∀ β : List (Fin 3), β ≠ [] → β.length ≤ 7 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hFb : ∀ β : List (Fin 3), β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf)
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : Fin 3 → ℝ) (hB : ∀ j y, ‖A j y‖ ≤ B j)
    (u : L2Cylinder p q E) (K : Set E) (hK : IsCompact K)
    (hVK : ∀ x, f x + coveredKernel (Cusp.Cartesian.kernel hr i) u x ∈ K)
    (α : List (Fin 3)) (ha : α.length ≤ 6) :
    MemLp (cylinderJet ax α (repoTransportSource hr i f A u)) 2 volume := by
  classical
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let g := coveredKernel k u
  let V := fun x => f x + g x
  have hk : ContDiff ℝ ∞ k := (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed
  have hc : HasCompactSupport k := (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
  have hg := coveredKernel_contDiff hc hk (Lp.memLp u)
  have hV : ContDiff ℝ ∞ (V ∘ cover3) := hf.add hg
  have hjet := smoothed_cylinderJet_fixed k hk hc (repoKernel_tsupport_cell hr i hp hq) u
  have hVL (β : List (Fin 3)) (hb : β ≠ []) (hh : β.length ≤ 7) :
      MemLp (cylinderJet ax β V) 2 volume :=
    MemLp.ae_eq (Filter.Eventually.of_forall fun x =>
      (cylinderJet_add β f g hf hg x).symm) ((hFL β hb hh).add (hjet β).1)
  let C := fun β => Classical.choose (hjet β).2
  have hC (β : List (Fin 3)) (x : Cylinder3 p q) : ‖cylinderJet ax β g x‖ ≤ C β :=
    Classical.choose_spec (hjet β).2 x
  let Λ := Bf + ∑ β ∈ Cusp.StripNorm.words (Fin 3) 3, max (C β) 0
  have hlow (β : List (Fin 3)) (hb : β.length ≤ 3) (x : Cylinder3 p q) :
      ‖cylinderJet ax β V x‖ ≤ Λ := by
    rw [cylinderJet_add β f g hf hg x]
    refine (norm_add_le _ _).trans (add_le_add (hFb β hb x) ?_)
    exact (hC β x).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun γ _ => le_max_right (C γ) 0)
        ((Cusp.StripNorm.mem_words).mpr hb)))
  let T := fun a (x : Cylinder3 p q) => A a (V x) (cylinderJet ax [a] V x)
  have hT (a : Fin 3) : ContDiff ℝ ∞ (T a ∘ cover3) := by
    have hh : (T a ∘ cover3) = fun x => (A a ∘ V ∘ cover3) x (mixed ax [a] (V ∘ cover3) x) := by
      funext x
      exact congrArg (A a (V (cover3 x))) (cylinderJet_cover3 ax [a] V x)
    rw [hh]
    exact ((hA a).comp hV).clm_apply (Cusp.Composition.smooth ax [a] hV)
  have hm (a : Fin 3) : MemLp (cylinderJet ax α (T a)) 2 volume :=
    cylinder_transport_term_memLp V hV (A a) (hA a) K hK hVK (B a) (hB a) Λ hlow hVL a α ha
  have he (x : Cylinder3 p q) : cylinderJet ax α (repoTransportSource hr i f A u) x =
      ∑ a : Fin 3, cylinderJet ax α (T a) x := by
    unfold cylinderJet
    have hfun : (repoTransportSource hr i f A u ∘ cover3) = ∑ a : Fin 3, T a ∘ cover3 := by
      funext x
      simp only [Function.comp_apply, Finset.sum_apply]
      rfl
    rw [hfun]
    exact (mixed_sum_local ax α Finset.univ (fun a => (hT a).contDiffAt)).2
  have hsum := memLp_finset_sum' Finset.univ (fun a _ => hm a)
  apply MemLp.ae_eq _ hsum
  exact Filter.Eventually.of_forall fun x => by simpa only [Finset.sum_apply] using (he x).symm

theorem repoTransportSource_memLp_of_proper [ProperSpace E]
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (hFL : ∀ β : List (Fin 3), β ≠ [] → β.length ≤ 7 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hFb : ∀ β : List (Fin 3), β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf)
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : Fin 3 → ℝ) (hB : ∀ j y, ‖A j y‖ ≤ B j)
    (u : L2Cylinder p q E) (α : List (Fin 3)) (ha : α.length ≤ 6) :
    MemLp (cylinderJet ax α (repoTransportSource hr i f A u)) 2 volume := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  obtain ⟨C,hC⟩ := (smoothed_cylinderJet_fixed k b.contDiff_normed b.hasCompactSupport_normed
    (repoKernel_tsupport_cell hr i hp hq) u []).2
  have nil_eq (g : Cylinder3 p q → E) (x : Cylinder3 p q) : cylinderJet ax [] g x = g x :=
    congrArg g (cover3_cylinderSection x)
  refine repoTransportSource_memLp hr i hp hq f hf hFL Bf hFb A hA B hB u
    (Metric.closedBall 0 (Bf+C)) (isCompact_closedBall _ _) ?_ α ha
  intro x
  rw [Metric.mem_closedBall, dist_zero_right]
  have h₁ := hFb [] (by simp) x
  have h₂ := hC x
  rw [nil_eq] at h₁ h₂
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

theorem repoTransportSource_memLp_all
    (m : ℕ) (hm₀ : 1 ≤ m)
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (hFL : ∀ β : List (Fin 3), β ≠ [] → β.length ≤ m+1 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hFb : ∀ β : List (Fin 3), β.length ≤ m → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf)
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : Fin 3 → ℝ) (hB : ∀ j y, ‖A j y‖ ≤ B j)
    (u : L2Cylinder p q E) (K : Set E) (hK : IsCompact K)
    (hVK : ∀ x, f x + coveredKernel (Cusp.Cartesian.kernel hr i) u x ∈ K)
    (α : List (Fin 3)) (ha : α.length ≤ m) :
    MemLp (cylinderJet ax α (repoTransportSource hr i f A u)) 2 volume := by
  classical
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let g := coveredKernel k u
  let V := fun x => f x + g x
  have hk : ContDiff ℝ ∞ k := (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed
  have hc : HasCompactSupport k := (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
  have hg := coveredKernel_contDiff hc hk (Lp.memLp u)
  have hV : ContDiff ℝ ∞ (V ∘ cover3) := hf.add hg
  have hjet := smoothed_cylinderJet_fixed k hk hc (repoKernel_tsupport_cell hr i hp hq) u
  have hVL (β : List (Fin 3)) (hb : β ≠ []) (hh : β.length ≤ m+1) :
      MemLp (cylinderJet ax β V) 2 volume :=
    MemLp.ae_eq (Filter.Eventually.of_forall fun x =>
      (cylinderJet_add β f g hf hg x).symm) ((hFL β hb hh).add (hjet β).1)
  let C := fun β => Classical.choose (hjet β).2
  have hC (β : List (Fin 3)) (x : Cylinder3 p q) : ‖cylinderJet ax β g x‖ ≤ C β :=
    Classical.choose_spec (hjet β).2 x
  let Λ := Bf + ∑ β ∈ Cusp.StripNorm.words (Fin 3) m, max (C β) 0
  have hlow (β : List (Fin 3)) (hb : β.length ≤ m) (x : Cylinder3 p q) :
      ‖cylinderJet ax β V x‖ ≤ Λ := by
    rw [cylinderJet_add β f g hf hg x]
    refine (norm_add_le _ _).trans (add_le_add (hFb β hb x) ?_)
    exact (hC β x).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun γ _ => le_max_right (C γ) 0)
        ((Cusp.StripNorm.mem_words).mpr hb)))
  let T := fun a (x : Cylinder3 p q) => A a (V x) (cylinderJet ax [a] V x)
  have hT (a : Fin 3) : ContDiff ℝ ∞ (T a ∘ cover3) := by
    have hh : (T a ∘ cover3) = fun x => (A a ∘ V ∘ cover3) x (mixed ax [a] (V ∘ cover3) x) := by
      funext x
      exact congrArg (A a (V (cover3 x))) (cylinderJet_cover3 ax [a] V x)
    rw [hh]
    exact ((hA a).comp hV).clm_apply (Cusp.Composition.smooth ax [a] hV)
  have hm (a : Fin 3) : MemLp (cylinderJet ax α (T a)) 2 volume :=
    cylinder_transport_term_memLp_tame m m hm₀ hm₀ (by omega) V hV (A a) (hA a) K hK hVK (B a) (hB a) Λ hlow hVL a α ha
  have he (x : Cylinder3 p q) : cylinderJet ax α (repoTransportSource hr i f A u) x =
      ∑ a : Fin 3, cylinderJet ax α (T a) x := by
    unfold cylinderJet
    have hfun : (repoTransportSource hr i f A u ∘ cover3) = ∑ a : Fin 3, T a ∘ cover3 := by
      funext x
      simp only [Function.comp_apply, Finset.sum_apply]
      rfl
    rw [hfun]
    exact (mixed_sum_local ax α Finset.univ (fun a => (hT a).contDiffAt)).2
  have hsum := memLp_finset_sum' Finset.univ (fun a _ => hm a)
  apply MemLp.ae_eq _ hsum
  exact Filter.Eventually.of_forall fun x => by simpa only [Finset.sum_apply] using (he x).symm

theorem repoTransportSource_memLp_all_of_proper [ProperSpace E]
    (m : ℕ) (hm₀ : 1 ≤ m)
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3))
    (hFL : ∀ β : List (Fin 3), β ≠ [] → β.length ≤ m+1 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hFb : ∀ β : List (Fin 3), β.length ≤ m → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf)
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (B : Fin 3 → ℝ) (hB : ∀ j y, ‖A j y‖ ≤ B j)
    (u : L2Cylinder p q E) (α : List (Fin 3)) (ha : α.length ≤ m) :
    MemLp (cylinderJet ax α (repoTransportSource hr i f A u)) 2 volume := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  obtain ⟨C,hC⟩ := (smoothed_cylinderJet_fixed k b.contDiff_normed b.hasCompactSupport_normed
    (repoKernel_tsupport_cell hr i hp hq) u []).2
  have nil_eq (g : Cylinder3 p q → E) (x : Cylinder3 p q) : cylinderJet ax [] g x = g x :=
    congrArg g (cover3_cylinderSection x)
  refine repoTransportSource_memLp_all m hm₀ hr i hp hq f hf hFL Bf hFb A hA B hB u
    (Metric.closedBall 0 (Bf+C)) (isCompact_closedBall _ _) ?_ α ha
  intro x
  rw [Metric.mem_closedBall, dist_zero_right]
  have h₁ := hFb [] (by simp) x
  have h₂ := hC x
  rw [nil_eq] at h₁ h₂
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoTransportSource_memLp

#print axioms Cusp.LocalConstruction.repoTransportSource_memLp_of_proper

#print axioms Cusp.LocalConstruction.repoTransportSource_memLp_all_of_proper
