import MHDFourCusp.TiltedJointPackedClock

/-!
# A uniform time estimate with the rate error chosen after the amplitude
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set Filter Topology MeasureTheory
open MaterialShrink (normalUnits packed packed_window)
open Cusp.Chain (mixed)
open Cusp.Cell (cellVolume)
open scoped ContDiff
variable {X D κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Fintype κ] [DecidableEq κ]

theorem flex_clock (A B : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin 3 → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i))
    (E H Δ P B₀ : ℝ) (hH : 0 ≤ H) (hd : 0 < Δ) (hp : 0 < P) (hB₀ : 0 ≤ B₀)
    (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ K : ℝ, K*ε^2 + 2*ε^5 ≤ (3/1000:ℝ)*i.k*ε →
    ∀ a b : Strip.Point 2, Icc a b ⊆ Icc A B → (∀ j, a j < b j) →
      Δ*ε^2 ≤ b 0 - a 0 → P ≤ (b 1 - a 1) * (b 2 - a 2) →
    ∀ (s₀ s₁ : ℝ) (m : ℝ → ℝ) (N : ℕ) (f : D → Frame.Q (Fin 2) X)
      (j : D → ℝ) (q : List κ → D → ℝ) (J V : ℝ → Icc a b → ℝ),
      s₀ ≤ s₁ → 16 ≤ N → m s₀ ≤ H*ε^50 → Spacing.Slab J V m s₀ s₁ →
      (∀ s ∈ Icc s₀ s₁, ∀ y : Icc a b,
        let x := s • e t + L y.val
        J s y = j x ∧ V s y = (Cusp.Chain.mixed e [t] f x).2.1.1 ∧ 0 < J s y ∧
          ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ f u) →
      (∀ y, J s₀ y ≤ 1 ∧ |V s₀ y + ε*i.k| ≤ K*ε^2) →
      (∀ y : Icc a b, ∀ β : List κ, β.length ≤ 13 →
        ‖Cusp.Chain.mixed e β (normalUnits ε ∘ f) (s₀ • e t + L y.val)‖ ≤ B₀) →
      (∀ u ∈ Icc s₀ s₁, Time.Clock m s₀ u (clockFactor i*ε) →
        (∀ s ∈ Icc s₀ u, ∀ y, J s y ≤ 1) →
        (∀ s ∈ Icc s₀ u, ∀ y, |V s y - V s₀ y| ≤ 2*ε^5) →
        ∀ s ∈ Icc s₀ u,
          let d := fun y : Icc a b => packed e t f j q ε (m s) N (s • e t + L y.val)
          Integrable d (cellVolume a b) ∧ (∫ y, d y ∂cellVolume a b) ≤ E) →
      Time.Clock m s₀ s₁ (clockFactor i*ε) ∧
      (∀ s ∈ Icc s₀ s₁, ∀ y, J s y ≤ 1) ∧
      (∀ s ∈ Icc s₀ s₁, ∀ y, |V s y - V s₀ y| ≤ ε^5) ∧
      ∀ s ∈ Ico s₀ s₁, ∀ v, HasDerivWithinAt m v (Ici s) s →
        ∀ y, -V s y / J s y ≤ (101/100)*(-v/m s) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,packed_window (X := X) A B L e t p hspace hL
    E H (clockFactor i) Δ P B₀ hH (clockFactor_pos i) hd hp hB₀] with ε hε hw
  intro K hsmall a b hsub hab hwidth harea s₀ s₁ m N f j q J V hs hN hstart slab hfield hin hi mass
  have he : 0 < ε := hε.1
  have he₁ := hε.2.le
  refine clock_by_improvement slab hs he hsmall (fun s hu y => (hfield s hu y).2.2.1)
    (fun y => (hin y).1) (fun y => (hin y).2) ?_
  intro u hu hc upper drift y
  have inc := Icc_subset_Icc_right (a := s₀) hu.2
  have cap (s) (ht : s ∈ Icc s₀ u) (z : Icc a b) : j (s • e t + L z.val) ∈ Icc (m s) 1 := by
    rw [← (hfield s (inc ht) z).1]
    exact ⟨(slab.least s (inc ht)).2 ⟨z,rfl⟩,upper s ht z⟩
  have h := hw a b hsub hab hwidth harea s₀ u _ m N f j q he₁ le_rfl hN hstart hc cap
    (fun s ht z => (hfield s (inc ht) z).2.2.2) (mass u hu hc upper drift) hi
  have ha := left_mem_Icc.mpr hs
  rw [(hfield u hu y).2.1,(hfield s₀ ha y).2.1,← Real.norm_eq_abs]
  let w := Cusp.Chain.mixed e [t] f (u • e t + L y.val) - Cusp.Chain.mixed e [t] f (s₀ • e t + L y.val)
  exact ((norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans (norm_snd_le w))).trans
    (((h u (right_mem_Icc.mpr hu.1) y [t]).1 (by simp)).1)

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.flex_clock
