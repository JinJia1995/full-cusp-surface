import OuterProfile
import PreLabel
import RestartCut
import PlaneCorridor

/-!
# A single smooth field for all restart data

The cutoff removes the central interval where the inverse characteristic
map becomes singular. Everywhere else the exterior inverse agrees with
the initial label before compression. Consequently, for all sufficiently
late restart times, the modified data are traces of one smooth field.
-/
namespace Cusp.Reg
open Set Frame Normal SimpleWave Strip
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [CompleteSpace D] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n : ℕ} {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ α d : ℝ} {K : Set (Q ι E)} {ref : Reference b f w x₀ K}

theorem fixed_restart (ax : Axes e t a y θ l lo up ref.r) (wave : Datum b A f w x₀)
    (tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0)
    (ha : 0 < α) (upper : ∀ q, α * deriv w q ≤ 1) (hd : 0 < d) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ V : D → E, ContDiff ℝ ∞ V ∧
      (∀ i, Function.Periodic V (ax.period i)) ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ σ → ∀ x, θ x = Plane.T w x₀ - τ →
        modify (restartCut l (ref.track (Plane.T w x₀) 0) d) (f x₀)
          (f ∘ preLabel w x₀ α (Plane.T w x₀ - τ) θ l) x = V x := by
  let T := Plane.T w x₀
  let c := ref.track T 0
  have center : c = Plane.X w T x₀ := by
    simp only [c,Reference.track,Function.comp_apply,ref.center,Plane.X]
  obtain ⟨ρ,pos,O,smooth,plane,outside⟩ := outer_profile ax wave tail (d/2) (half_pos hd)
  refine ⟨min ρ ref.r,lt_min pos ref.width,modify (restartCut l c d) (f x₀) O,
    modify_smooth _ (restartCut_smooth _ _ hd) smooth,?_,?_⟩
  · intro i x
    have clock : θ (x + ax.period i) = θ x := by rw [map_add,(ax.common_period i).1,add_zero]
    have space : l (x + ax.period i) = l x := by rw [map_add,(ax.common_period i).2,add_zero]
    simp only [modify,restartCut,space,plane _ _ clock space]
  · intro τ hτ short x hx
    rcases le_or_gt |l x-c| (d/2) with near | far
    · rw [modify_zero _ _ (restartCut_zero hd near),modify_zero _ _ (restartCut_zero hd near)]
    have hh : T-τ ∈ Ico 0 T :=
      ⟨(sub_pos.mpr ((short.trans (min_le_right _ _)).trans_lt ref.time)).le,sub_lt_self _ hτ⟩
    have time : θ x ∈ Icc 0 (T-τ) := by rw [hx]; exact ⟨hh.1,le_rfl⟩
    have root := (preLabel_germ θ l wave.compression ha upper hh time).eq_of_nhds
    have close : |θ x-T| ≤ ρ := by
      rw [hx,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hτ]
      exact short.trans (min_le_left _ _)
    rw [center] at far
    have eq := (outside x close far.le).2.1 _ root
    rw [modify,modify,Function.comp_apply,eq]

end Cusp.Reg
