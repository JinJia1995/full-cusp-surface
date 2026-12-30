import MHDFourCusp.TiltedChartTrial

/-!
# Transport the normal curvature from the entrance to late open slices

Use the second normal word in the packed estimate. No terminal
convexity or derivative on a cut at or beyond the supremum is tested.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart)

theorem Budget.late_bend (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
    (∀ y : Icc a b, 2*k ≤ jet [some 0,some 0] (d.q.J ∘ d.F) (atLabel 0 y)) →
    ∀ᶠ s in 𝓝[<] d.T, ∀ y : Icc a b,
      k < (jet [some 0,some 0] (state d.q ∘ d.F) (atLabel s y)).2.1.1 := by
  have small : ∀ᶠ x : ℝ in 𝓝 0, x^5 < k/2 :=
    (show ContinuousAt (fun x : ℝ => x^5) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using half_pos hk)
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds,
    packed_last (X := State) w.A w.C (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j)
      w.E w.Δ w.area w.B₀ w.J₀ w.hΔ w.ha w.hB i] with ε he fee pack
  change 0 < ε at he
  intro P u q₀ t₀ a b g d curve
  have width : w.Δ*ε^2 ≤ b 0-a 0 := by
    linarith only [d.left,d.right,mul_pos w.hΔ (pow_pos he 2)]
  obtain ⟨_,_,trace⟩ := pack a b d.sub d.sides width d.area 0 d.T d.N
    (state d.q ∘ d.F) (fun β => jet β (d.q.Φ ∘ d.F)) d.S d.pos d.order d.low
    (fun s hs y => ⟨(d.data s hs y).1.valid.positive,(d.data s hs y).2.2.2.1⟩)
    (fun y => ⟨d.cap y,d.rate y⟩) d.jets d.paid d.upper
    (fun short => d.restart (by simpa only [zero_add] using short))
  obtain ⟨v,_,_,dev,entry⟩ := trace [some 0,some 0] (by simp)
  have late : ∀ᶠ s : ℝ in 𝓝 d.T, (w.B₀+1)*(d.T-s) < k/2 :=
    (show ContinuousAt (fun s => (w.B₀+1)*(d.T-s)) d.T by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos hk)
  let j := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)
  let L := fun s (y : Icc a b) => jet [some 0,some 0] (state d.q ∘ d.F) (atLabel s y)
  have proj (X Y : Q) : |X.2.1.1-Y.2.1.1| ≤ ‖X-Y‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (X-Y).2.1).trans
      ((norm_fst_le (X-Y).2).trans (norm_snd_le (X-Y)))
  filter_upwards [Ico_mem_nhdsLT d.pos,late.filter_mono nhdsWithin_le_nhds] with s hs cost
  intro y
  have start : 2*k ≤ (L 0 y).2.1.1 :=
    (curve y).trans_eq (jet_linear (d.data 0 ⟨le_rfl,d.pos⟩ y).2.2.2.1.self_of_nhds j
      [some 0,some 0])
  have hs₀ := (proj (v y) (L 0 y)).trans (entry y)
  have hs₁ := (proj (v y) (L s y)).trans (dev s hs y)
  change k < (L s y).2.1.1
  linarith only [start,fee,cost,(abs_le.mp hs₀).1,(abs_le.mp hs₁).2]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
