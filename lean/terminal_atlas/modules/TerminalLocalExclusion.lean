import TerminalSingularSet
import TerminalSmoothImage

namespace Cusp.TerminalUpgrade

open Set

/-- A local exterior bound is enough: the complementary chart is compact,
and its scaled derivative bound is divided by a spacing bounded from zero
near a point outside the terminal zero image. -/
theorem not_physicalGradientSingular_off_zero_image
    {A X : Type*} [TopologicalSpace A] [CompactSpace A] [MetricSpace X]
    {clock g : X → ℝ} {T : ℝ} {x : X}
    {P : ℝ → A → X} {P₀ : A → X} {J : ℝ → A → ℝ} {J₀ : A → ℝ}
    {C r₀ δ₀ B : ℝ} (hC : 0 ≤ C) (hr : 0 < r₀) (hd : 0 < δ₀)
    (contP : Continuous P₀) (contJ : Continuous J₀) (nonneg : ∀ z, 0 ≤ J₀ z)
    (limP : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T, ∀ z,
      dist (P t z) (P₀ z) < ε)
    (limJ : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T, ∀ z,
      |J t z - J₀ z| < ε)
    (scaled : ∀ t ∈ Ioo (T-δ₀) T, ∀ z, J t z * g (P t z) ≤ C)
    (outer : ∀ y, dist y x < r₀ → clock y ∈ Ioo (T-δ₀) T →
      y ∉ range (P (clock y)) → g y ≤ B)
    (off : ∀ z, J₀ z = 0 → P₀ z ≠ x) :
    ¬ PhysicalGradientSingular clock g T x := by
  intro singular
  have cs : Continuous (fun z => J₀ z + dist (P₀ z) x) :=
    contJ.add (contP.dist continuous_const)
  have pos (z : A) : 0 < J₀ z + dist (P₀ z) x := by
    rcases (nonneg z).eq_or_lt with hz | hz
    · rw [← hz,zero_add]
      exact dist_pos.mpr (off z hz.symm)
    · exact add_pos_of_pos_of_nonneg hz dist_nonneg
  obtain ⟨η,hη,away⟩ : ∃ η > 0, ∀ z, η ≤ J₀ z + dist (P₀ z) x := by
    cases isEmpty_or_nonempty A with
    | inl h => exact ⟨1,one_pos,fun z => (h.false z).elim⟩
    | inr h =>
      obtain ⟨z,-,hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cs.continuousOn
      exact ⟨_,pos z,fun u => hz (mem_univ u)⟩
  obtain ⟨δP,hP,nearP⟩ := limP (η/4) (by positivity)
  obtain ⟨δJ,hJ,nearJ⟩ := limJ (η/4) (by positivity)
  let δ := min δ₀ (min δP δJ)
  have hδ : 0 < δ := lt_min hd (lt_min hP hJ)
  let r := min r₀ (η/4)
  have hrs : 0 < r := lt_min hr (by positivity)
  obtain ⟨y,hy,ht,hu⟩ := singular r hrs δ hδ (max B (C/(η/4)))
  have reduce (d : ℝ) (hle : δ ≤ d) : clock y ∈ Ioo (T-d) T :=
    ⟨(sub_le_sub_left hle _).trans_lt ht.1,ht.2⟩
  have hbase := reduce δ₀ (min_le_left _ _)
  by_cases hin : y ∈ range (P (clock y))
  · obtain ⟨z,hz⟩ := hin
    have htimeP := reduce δP ((min_le_right _ _).trans (min_le_left _ _))
    have htimeJ := reduce δJ ((min_le_right _ _).trans (min_le_right _ _))
    have near : dist (P₀ z) x < η/2 := by
      have tri := dist_triangle (P₀ z) y x
      have p := nearP _ htimeP z
      rw [hz,dist_comm] at p
      have h := hy.trans_le (min_le_right r₀ (η/4))
      linarith only [tri,p,h]
    have jlo : η/4 ≤ J (clock y) z :=
      by linarith only [away z,near,(abs_lt.mp (nearJ _ htimeJ z)).1]
    have prod := scaled (clock y) hbase z
    rw [hz] at prod
    have hjpos : 0 < J (clock y) z := (by positivity : 0 < η/4).trans_le jlo
    have bd : g y ≤ C / (η/4) :=
      ((le_div_iff₀ hjpos).2 (by rwa [mul_comm])).trans
        (div_le_div_of_nonneg_left hC (by positivity) jlo)
    exact (not_lt_of_ge (bd.trans (le_max_right _ _))) hu
  · exact (not_lt_of_ge ((outer y (hy.trans_le (min_le_left _ _)) hbase hin).trans
      (le_max_left _ _))) hu

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.not_physicalGradientSingular_off_zero_image
