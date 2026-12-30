import MHDFourCusp.PrefixCartesianBounds
import MHDFourCusp.PressureValueBound

/-! On a positive-spacing trial prefix the weighted supremum estimates
give ordinary Cartesian bounds of the order needed for a local
Cauchy restart. This does not assert the chart can already be
continued through that restart. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)

theorem cartesian_on_positive_family {I : Type} {q : Chart} {b : I → Box}
    {v : ℝ → ℝ} {u : State} {r R D c B j : ℝ} {M N : ℕ} {K₀ : Set Q}
    (h : ∀ a, Top.Tube (b a) q v u r R D c) (hK : IsCompact K₀)
    (hk : ∀ a, (b a).On (fun x => state q x ∈ K₀))
    (hr : ∀ w ∈ K₀, (symbols q.e).RegularAt w)
    (hj : 0 < j) (hFloor : ∀ a, ∀ t ∈ Icc (b a).start (b a).stop, j ≤ Top.μ (b a) q t)
    (hB : 0 ≤ B) (hSup : ∀ a, ∀ t ∈ Icc (b a).start (b a).stop,
      Hierarchy.sliceSup (b a) q N B t)
    (hM : M + Weights.sob 3 ≤ N) :
    ∃ C ≥ (0:ℝ), ∀ a, ∀ t ∈ Icc (b a).start (b a).stop, ∀ z ∈ Icc (b a).lo (b a).hi,
      ∀ α : Word, α.length ≤ M → ‖jet α q.u (q.graph (event t z))‖ ≤ C := by
  let S := {p : I × ℝ × PressureEnergy.Space //
    p.2.1 ∈ Icc (b p.1).start (b p.1).stop ∧ p.2.2 ∈ Icc (b p.1).lo (b p.1).hi}
  let z : S → Point := fun p => event p.1.2.1 p.1.2.2
  let K := K₀ ∩ {w : Q | j ≤ w.2.1.1}
  have hK' : IsCompact K :=
    hK.inter_right (isClosed_le continuous_const continuous_snd.fst.fst)
  have hmem (p : S) : state q (z p) ∈ K := by
    exact ⟨hk p.1.1 _ p.2.1 _ p.2.2,
      (hFloor p.1.1 _ p.2.1).trans ((h p.1.1).toStrip.lower p.2.1 p.2.2)⟩
  have hSmooth (p : S) := (h p.1.1).smooth _ p.2.1 _ p.2.2
  have hstate : SmoothJetBound z M (fun _ => state q) := by
    refine ⟨fun p => (hSmooth p).packed,?_⟩
    intro α hα
    cases α with
    | nil =>
      refine ⟨max 0 R,le_max_left _ _,fun p => ?_⟩
      exact ((h p.1.1).bounded _ p.2.1 _ p.2.2).trans (le_max_right _ _)
    | cons i α =>
      let β := i::α
      let e := -Products.highLoss β
      let A := max 1 (j^e)
      refine ⟨B*A,mul_nonneg hB (zero_le_one.trans (le_max_left _ _)),fun p => ?_⟩
      have hs := hSup p.1.1 _ p.2.1 _ p.2.2
      have hk₀ : B ≤ B*A := le_mul_of_one_le_right hB (le_max_left _ _)
      by_cases hl : β.length < 7 * Weights.sob 3
      · exact (hs.low β (by simp [β]) hl (by change β.length ≤ M at hα; omega)).trans hk₀
      · have hb := hs.high β (le_of_not_gt hl) (by change β.length ≤ M at hα; omega)
        have hμ := hFloor p.1.1 _ p.2.1
        have hμ₁ := ((h p.1.1).toStrip.lower p.2.1 p.2.2).trans
          ((h p.1.1).upper _ p.2.1 _ p.2.2)
        have hpow : Top.μ (b p.1.1) q p.1.2.1 ^ e ≤ A := by
          rcases le_or_gt 0 e with he|he
          · exact (Real.rpow_le_rpow (hj.le.trans hμ) hμ₁ he).trans (by
              rw [Real.one_rpow]; exact le_max_left _ _)
          · exact (Real.rpow_le_rpow_of_nonpos hj hμ he.le).trans (le_max_right _ _)
        exact hb.trans (mul_le_mul_of_nonneg_left hpow hB)
  obtain ⟨C,hC,hBound⟩ := cartesian_from_pressure hK' hmem
    (fun w hw => ⟨hr w hw.1,hj.trans_le hw.2⟩) hSmooth hstate
  exact ⟨C,hC,fun a t ht z hz α ha => hBound α ha ⟨(a,t,z),ht,hz⟩⟩

theorem cartesian_on_positive_prefix {q : Chart} {b : Box}
    {v : ℝ → ℝ} {u : State} {r R D c B j : ℝ} {M N : ℕ} {K₀ : Set Q}
    (h : Top.Tube b q v u r R D c) (hK : IsCompact K₀)
    (hk : b.On (fun x => state q x ∈ K₀))
    (hr : ∀ w ∈ K₀, (symbols q.e).RegularAt w)
    (hj : 0 < j) (hFloor : ∀ t ∈ Icc b.start b.stop, j ≤ Top.μ b q t)
    (hSup : ∀ t ∈ Icc b.start b.stop, Hierarchy.sliceSup b q N B t)
    (hM : M + Weights.sob 3 ≤ N) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi,
      ∀ α : Word, α.length ≤ M → ‖jet α q.u (q.graph (event t z))‖ ≤ C := by
  have hB : 0 ≤ B := zero_le_one.trans
    (hSup b.start (left_mem_Icc.mpr b.time) b.lo (left_mem_Icc.mpr b.sides)).one
  obtain ⟨C,hC,hh⟩ := cartesian_on_positive_family (b := fun _ : Unit => b)
    (fun _ => h) hK (fun _ => hk) hr hj (fun _ => hFloor) hB (fun _ => hSup) hM
  exact ⟨C,hC,hh ()⟩

end MHDFourCusp.MHD.PressureWord.Ordinary
end
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.cartesian_on_positive_prefix
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.cartesian_on_positive_family
