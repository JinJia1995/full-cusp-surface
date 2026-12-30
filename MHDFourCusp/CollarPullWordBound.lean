import MHDFourCusp.CollarAllJets
import MHDFourCusp.CollarChartPullback

/-! Uniform bounds for ordered pressure derivatives follow from ordinary
jets of the pulled-back datum and of the coefficients of each direction. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Filter Topology
open PressureRows (Chart D db)
open scoped ContDiff
variable {S E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : S → Point} {f : S → Point → E} {N : ℕ}

def SmoothJetBound (z : S → Point) (N : ℕ) (f : S → Point → E) :=
  (∀ p, ContDiffAt ℝ ∞ (f p) (z p)) ∧
    (∀ α : Word, α.length ≤ N → Bound (fun p => jet α (f p) (z p)))

namespace SmoothJetBound

theorem reduce (h : SmoothJetBound z (N+1) f) : SmoothJetBound z N f :=
  ⟨h.1,fun α ha => h.2 α (ha.trans (Nat.le_succ _))⟩

theorem add {v : S → Point → E} (h : SmoothJetBound z N f) (hv : SmoothJetBound z N v) :
    SmoothJetBound z N (fun p y => f p y+v p y) := by
  refine ⟨fun p => (h.1 p).add (hv.1 p),fun α ha => ((h.2 α ha).add (hv.2 α ha)).congr ?_⟩
  intro p
  exact (jet_add (h.1 p) (hv.1 p) α).symm

theorem diff (h : SmoothJetBound z (N+1) f) (i : Index) :
    SmoothJetBound z N (fun p => step i (f p)) :=
  ⟨fun p => step_smooth (h.1 p) i,fun α ha => (h.2 (i::α) (by simp; omega)).congr
    (fun p => congrFun (jet_cons i α (f p)) (z p))⟩

theorem linear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : SmoothJetBound z N f) (L : E →L[ℝ] F) :
    SmoothJetBound z N (fun p y => L (f p y)) := by
  refine ⟨fun p => L.contDiff.contDiffAt.comp _ (h.1 p),?_⟩
  intro α ha
  have hb : Bound (fun _ : S => L) := ⟨‖L‖,norm_nonneg _,fun _ => le_rfl⟩
  exact (hb.apply (h.2 α ha)).congr fun p => (jet_linear (h.1 p) L α).symm

theorem smul {a : S → Point → ℝ} (ha : SmoothJetBound z N a) (h : SmoothJetBound z N f) :
    SmoothJetBound z N (fun p y => a p y • f p y) := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let A := fun p y => L (a p y)
  have hA : SmoothJetBound z N A := ha.linear L
  refine ⟨fun p => (ha.1 p).smul (h.1 p),?_⟩
  intro α hn
  have hb : Bound (fun p => terms 0 α (A p) (f p) (z p)) := by
    refine Bound.list (Commutator.splits 0 α)
      (fun u p => jet u.1 (A p) (z p) (jet u.2 (f p) (z p))) ?_
    rintro ⟨β,γ⟩ hbg
    have hlen := (Commutator.order_of_split hbg).2
    exact (hA.2 β (by omega)).apply (h.2 γ (by omega))
  exact hb.congr fun p => (leibniz (hA.1 p) (h.1 p) α).symm

end SmoothJetBound

theorem pullStep_bound (g : S → Chart) (i : Index)
    (hs : SmoothJetBound z N (fun p => (g p).graphSlope (Cartesian.e i)))
    (hf : SmoothJetBound z (N+1) f) :
    SmoothJetBound z N (fun p => (g p).pullStep i (f p)) :=
  (hf.diff i).add (hs.smul (hf.diff (some 0)))

theorem pullWord_bound (g : S → Chart)
    (hSlope : ∀ i : Index, SmoothJetBound z N (fun p => (g p).graphSlope (Cartesian.e i)))
    (hF : SmoothJetBound z N f) (α : Word) (hα : α.length ≤ N) :
    Bound (fun p => (g p).pullWord α (f p) (z p)) := by
  induction α generalizing N f with
  | nil => exact hF.2 [] (by simp)
  | cons i α ih =>
    cases N with
    | zero => simp at hα
    | succ N =>
      have hs := fun i => (hSlope i).reduce
      exact ih hs (pullStep_bound g i (hs i) hF) (by simp at hα; omega)

end MHDFourCusp.MHD.PressureWord.Ordinary
end
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.pullWord_bound
