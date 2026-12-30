import MHDFourCusp.GeneralGraphGain

/-!
# March through a graph family with a uniform positive height gain

The interpolation parameter is advanced in finitely many steps.
Neither an assumed lifespan nor a limiting solution is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 370000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Regional (Paths)
open scoped ContDiff

theorem finite_steps (P : ℝ → Prop) {d : ℝ} (hd : 0 < d) (h₀ : P 0)
    (hstep : ∀ s ∈ Icc (0:ℝ) 1, P s → ∀ t ∈ Icc s 1, t-s ≤ d → P t) : P 1 := by
  have hi (n : ℕ) : P (min 1 (n*d)) := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      have hn : 0 ≤ (n:ℝ)*d := by positivity
      rw [Nat.cast_succ,add_mul,one_mul]
      refine hstep _ ⟨le_min zero_le_one hn,min_le_left _ _⟩ ih _
        ⟨min_le_min le_rfl (le_add_of_nonneg_right hd.le),min_le_left _ _⟩ ?_
      rw [sub_le_iff_le_add,add_min]
      exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_left hd.le))
        ((min_le_right _ _).trans_eq (add_comm _ _))
  obtain ⟨n,hn⟩ := exists_nat_gt (1/d)
  simpa only [min_eq_left ((div_lt_iff₀ hd).mp hn).le] using hi n

theorem advance {F : ℝ → ℝ → ℝ} {D H M r b ε : ℝ} {φ : ℝ → State}
    (h : Paths F D H M) (hM : 0 < M) (hr : 0 < r)
    (h₀ : Reached b φ ε (F 0))
    (step : ∀ s ∈ Icc (0:ℝ) 1, Reached b φ ε (F s) →
      ∃ V, Patch b φ ε (fun x => F s x + r) V) :
    Reached b φ ε (F 1) := by
  refine finite_steps (fun s => Reached b φ ε (F s)) (div_pos (half_pos hr) hM) h₀ ?_
  intro s hs reached t ht small
  obtain ⟨V,hv⟩ := step s hs reached
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans ht.1,ht.2⟩
  refine ⟨_,V,hv,?_⟩
  intro x
  have h₁ := h.growth s hs t ht' ht.1 x
  have h₂ := (le_div_iff₀' hM).mp small
  exact sub_lt_iff_lt_add'.mp (h₁.trans_lt (h₂.trans_lt (half_lt_self hr)))

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.advance
