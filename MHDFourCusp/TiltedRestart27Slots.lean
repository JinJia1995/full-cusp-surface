import MHDFourCusp.PrefixCartesianBounds
import MHDFourCusp.TiltedRestart27ArrivalJets

/-!
# Cartesian words with varying pressure charts

Only spatial changes of variable are made here. Their coefficients
use the packed spacing and the two slopes. The time words come from
the differential equation on the physical germ of each chart, so no
compactness of a set of varying eigensystems is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Set Filter Topology
open PressureRows (Chart D db dy label)
open scoped ContDiff
variable {S E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : S → Point} {f : S → Point → E} {N : ℕ} {g : S → Chart}

theorem spatialWord_bound (g : S → Chart)
    (hSlope : ∀ i : Fin 3, SmoothJetBound z N (fun p => cartesianSlope (g p) (some i)))
    (hF : SmoothJetBound z N f) (α : Word) (time : none ∉ α) (hα : α.length ≤ N) :
    Bound (fun p => (g p).cartesianWord α (f p) (z p)) := by
  induction α generalizing N f with
  | nil => exact hF.2 [] (by simp)
  | cons i α ih =>
    cases N with
    | zero => simp at hα
    | succ N =>
      cases i with
      | none => exact (time (List.mem_cons_self ..)).elim
      | some i =>
        have hs := fun i => (hSlope i).reduce
        exact ih hs (cartesianStep_bound g (some i) (hs i) hF)
          (fun h => time (List.mem_cons_of_mem _ h)) (by simp at hα; omega)

def spatialRatio (i : Fin 3) (w : Q) :=
  Fin.cases (w.2.1.1-1) (fun k : Fin 2 => w.2.1.2 k) i / w.2.1.1

theorem ratio_smooth {w : Q} (hj : 0 < w.2.1.1) (i : Fin 3) :
    ContDiffAt ℝ ∞ (spatialRatio i) w := by
  have hJ : ContDiffAt ℝ ∞ (fun v : Q => v.2.1.1) w :=
    contDiffAt_fst.comp w (contDiffAt_fst.comp w contDiffAt_snd)
  refine ContDiffAt.div ?_ hJ hj.ne'
  refine Fin.cases ?_ (fun k => ?_) i
  · exact hJ.sub contDiffAt_const
  have hK : ContDiffAt ℝ ∞ (fun v : Q => v.2.1.2) w :=
    contDiffAt_snd.comp w (contDiffAt_fst.comp w contDiffAt_snd)
  exact (contDiffAt_pi.mp hK) k

theorem spatial_from_varying {δ : ℝ} (hδ : 0 < δ) (floor : ∀ p, δ ≤ (g p).J (z p))
    (hs : ∀ p, Smooth (g p) (z p))
    (h : SmoothJetBound z N (fun p => state (g p)))
    (α : Word) (time : none ∉ α) (hα : α.length ≤ N) :
    Bound (fun p => jet α (g p).u ((g p).graph (z p))) := by
  obtain ⟨C,_,bound⟩ := h.2 [] (by simp)
  let K := Metric.closedBall (0 : Q) C ∩ {v : Q | δ ≤ v.2.1.1}
  have compact : IsCompact K := (isCompact_closedBall (0 : Q) C).inter_right
    (isClosed_le continuous_const continuous_snd.fst.fst)
  have mem (p) : state (g p) (z p) ∈ K := by
    refine ⟨?_,floor p⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact bound p
  have slopes (i : Fin 3) :
      SmoothJetBound z N (fun p => cartesianSlope (g p) (some i)) := by
    have hc := h.comp compact mem (fun w hw => ratio_smooth (hδ.trans_le hw.2) i)
    apply hc.germ
    intro p
    filter_upwards [(hs p).valid_germ] with w hw
    rw [cartesianSlope,slopeNumerator_eq hw]
    rfl
  have pull : SmoothJetBound z N (fun p => (g p).u ∘ (g p).graph) :=
    h.linear (ContinuousLinearMap.fst ℝ State _)
  exact (spatialWord_bound g slopes pull α time hα).congr
    (fun p => (Chart.cartesianWord_eq (hs p).valid_germ (hs p).physical α).symm)

theorem varying_cartesian {δ : ℝ} (hδ : 0 < δ) (floor : ∀ p, δ ≤ (g p).J (z p))
    (hs : ∀ p, Smooth (g p) (z p))
    (h : SmoothJetBound z N (fun p => state (g p)))
    {K : Set State} (hK : IsCompact K) (safe : K ⊆ Ω)
    (range : ∀ p, (g p).U (z p) ∈ K) :
    ∃ C ≥ (0:ℝ), ∀ α : Word, α.length ≤ N → ∀ p,
      ‖jet α (g p).u ((g p).graph (z p))‖ ≤ C := by
  let U := fun p => (g p).u
  let y := fun p => (g p).graph (z p)
  have eq (p) : step none (U p) =ᶠ[𝓝 (y p)]
      fun x => -(∑ j : Fin 3, symbol j (U p x) (step (some j) (U p) x)) :=
    (hs p).valid.physical.mono fun _ hw => eq_neg_of_add_eq_zero_left hw.2
  exact uniform_words (all (Q := U) (z := y) hK range (fun p => (hs p).physical)
    symbol (fun j w hw => symbol_smooth j (safe hw)) eq
    (spatial_from_varying hδ floor hs h))

end MHDFourCusp.MHD.PressureWord.Ordinary
end
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.varying_cartesian
