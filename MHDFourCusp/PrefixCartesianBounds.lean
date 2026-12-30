import MHDFourCusp.PrefixCartesianWords
import MHDFourCusp.CollarJetAlgebra
import MHDFourCusp.PressureResidueFullColumns

/-! At a positive spacing floor, the ordered Cartesian words are
bounded by the pressure-state words of the same order. The time
coefficient is the actual pressure graph speed, including the
(J\sigma) correction, rather than the eigenvalue alone. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Set Filter Topology
open PressureRows (Chart D db dy label)
open Divergence (dt)
open scoped ContDiff Topology
variable {S E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : S → Point} {f : S → Point → E} {N : ℕ}

def cartesianSlope (g : Chart) (i : Index) (w : Point) : ℝ :=
  (D (Cartesian.e i) g.Φ w - label (Cartesian.e i)) / g.J w

theorem cartesianStep_bound (g : S → Chart) (i : Index)
    (hs : SmoothJetBound z N (fun p => cartesianSlope (g p) i))
    (hf : SmoothJetBound z (N+1) f) :
    SmoothJetBound z N (fun p => (g p).cartesianStep i (f p)) :=
  (hf.diff i).sub (hs.smul (hf.diff (some 0)))

theorem cartesianWord_bound (g : S → Chart)
    (hSlope : ∀ i : Index, SmoothJetBound z N (fun p => cartesianSlope (g p) i))
    (hF : SmoothJetBound z N f) (α : Word) (hα : α.length ≤ N) :
    Bound (fun p => (g p).cartesianWord α (f p) (z p)) := by
  induction α generalizing N f with
  | nil => exact hF.2 [] (by simp)
  | cons i α ih =>
    cases N with
    | zero => simp at hα
    | succ N =>
      have hs := fun i => (hSlope i).reduce
      exact ih hs (cartesianStep_bound g i (hs i) hF) (by simp at hα; omega)

def slopeNumerator (g : Chart) (i : Index) (w : Q) : ℝ :=
  match i with
  | none => Sobolev.graphSpeed g w
  | some j => Fin.cases (w.2.1.1-1) (fun k : Fin 2 => w.2.1.2 k) j

def stateSlope (g : Chart) (i : Index) (w : Q) : ℝ :=
  slopeNumerator g i w / w.2.1.1

theorem slopeNumerator_eq {g : Chart} {w : Point} (h : g.Valid w) (i : Index) :
    D (Cartesian.e i) g.Φ w - label (Cartesian.e i) = slopeNumerator g i (state g w) := by
  cases i with
  | none =>
    change D dt g.Φ w - label dt = Sobolev.graphSpeed g (state g w)
    rw [PressureRows.label_t,sub_zero]
    exact h.base.values.1
  | some j =>
    refine Fin.cases ?_ (fun k => ?_) j
    · change D db g.Φ w - label db = g.J w - 1
      rw [PressureRows.label_b]
      rfl
    · change D (dy k) g.Φ w - label (dy k) = g.K k w
      rw [PressureRows.label_y,sub_zero]
      rfl

theorem stateSlope_smooth {g : Chart} {w : Q}
    (h : (symbols g.e).RegularAt w) (hj : 0 < w.2.1.1) (i : Index) :
    ContDiffAt ℝ ∞ (stateSlope g i) w := by
  have hJ : ContDiffAt ℝ ∞ (fun v : Q => v.2.1.1) w :=
    contDiffAt_fst.comp w (contDiffAt_fst.comp w contDiffAt_snd)
  refine ContDiffAt.div ?_ hJ hj.ne'
  cases i with
  | none =>
    change ContDiffAt ℝ ∞ (Sobolev.graphSpeed g) w
    have hl : ContDiffAt ℝ ∞ (fun p : Q => (p.1,p.2.1.2)) w :=
      contDiffAt_fst.prodMk (contDiffAt_snd.comp w (contDiffAt_fst.comp w contDiffAt_snd))
    exact (h.Λ.comp w hl).sub (hJ.mul h.smooth.σ)
  | some j =>
    refine Fin.cases ?_ (fun k => ?_) j
    · exact hJ.sub contDiffAt_const
    · have hK : ContDiffAt ℝ ∞ (fun v : Q => v.2.1.2) w :=
        contDiffAt_snd.comp w (contDiffAt_fst.comp w contDiffAt_snd)
      exact (contDiffAt_pi.mp hK) k

theorem cartesian_from_pressure {g : Chart} {K : Set Q}
    (hK : IsCompact K) (hk : ∀ p, state g (z p) ∈ K)
    (hr : ∀ w ∈ K, (symbols g.e).RegularAt w ∧ 0 < w.2.1.1)
    (hs : ∀ p, Smooth g (z p))
    (h : SmoothJetBound z N (fun _ => state g)) :
    ∃ C ≥ (0:ℝ), ∀ α : Word, α.length ≤ N → ∀ p,
      ‖jet α g.u (g.graph (z p))‖ ≤ C := by
  have hSlope (i : Index) : SmoothJetBound z N (fun _ => cartesianSlope g i) := by
    have hcomp := h.comp hK hk (fun w hw => stateSlope_smooth (hr w hw).1 (hr w hw).2 i)
    apply hcomp.germ
    intro p
    filter_upwards [(hs p).valid_germ] with w hw
    unfold cartesianSlope stateSlope
    rw [slopeNumerator_eq hw]
    rfl
  have hf : SmoothJetBound z N (fun _ => g.u ∘ g.graph) :=
    h.linear (ContinuousLinearMap.fst ℝ State _)
  apply uniform_words
  intro m α _ ha
  have hh := cartesianWord_bound (fun _ => g) hSlope hf α ha
  exact hh.congr (fun p => (Chart.cartesianWord_eq (hs p).valid_germ (hs p).physical α).symm)

end MHDFourCusp.MHD.PressureWord.Ordinary
end

#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.cartesian_from_pressure
