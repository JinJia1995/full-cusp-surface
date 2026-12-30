import MHDFourCusp.TiltedCoveredCutFamily
import MHDFourCusp.TiltedAttachedOldBrackets
import MHDFourCusp.TiltedAttachedRoots

/-! On a covered physical band, the new pressure brackets are obtained
from the old solution and a single finite-energy restart budget. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.FullBoundary Set Filter
open scoped ContDiff Topology

def pressureLine (y : Space) (x : ℝ) : Space := y+x • (Pi.single 0 1 : Space)

def pressureOnLine (u : Divergence.Field) (ell : State →L[ℝ] ℝ)
    (τ : ℝ) (y : Space) : ℝ → ℝ :=
  fun x => ell (u (event τ (pressureLine y x)))

structure OldRestartBracket (u : Divergence.Field) (R T : Space → ℝ)
    (ell : State →L[ℝ] ℝ) (a s₀ k : ℝ) (y : Space) (l r A B d δ γ : ℝ) : Prop where
  width : l < r
  flat : ∀ x ∈ Icc l r, R (pressureLine y x) = a+s₀*k ∧
    T (pressureLine y x)-R (pressureLine y x) = d
  leftRoom : pressureOnLine u ell (a+s₀*k) y l ≤ A-δ
  rightRoom : B+δ ≤ pressureOnLine u ell (a+s₀*k) y r
  slope : ∀ x ∈ Icc l r, γ ≤ deriv (pressureOnLine u ell (a+s₀*k) y) x

/-- Produce a new bracket in the same physical development from only
genuine old traces and a physical pressure window. No hypothesis about
a derivative of the cutoff data is used. -/
theorem covered_old_pressure_restart :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I K : Type} {datum : Cauchy.Datum}
      (u : Development (Cauchy.problem Ω datum)) (hu : Greatest u)
      (c a b d H D₀ m M δ γ C : ℝ)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d)
      (hH : 0 ≤ H) (hD : 0 ≤ D₀) (hm : 0 < m)
      (hδ : 0 < δ) (hγ : 0 < γ) (hC : 0 ≤ C)
      (ell : State →L[ℝ] ℝ) (R T : I → Space → ℝ)
      (geom : CoveredCutGeometry u c a b d ρ R T)
      (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
        ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) α (R i) x‖ ≤ H)
      (core : RealCoreSamples I K R (fun _ => u.sol) m M)
      (exterior : I → Space → Prop)
      (outerReg : ∀ i x, exterior i x →
        ContDiffAt ℝ ∞ u.sol (graphEvent (R i) x) ∧
        ∀ β : PressureWord.Word, β.length ≤ 6 →
          ‖PressureWord.jet β u.sol (graphEvent (R i) x)‖ ≤ D₀)
      (cover : ∀ i x, |x 0-c| ≤ b →
        exterior i x ∨ ∃ p : K, core.i p = i ∧ core.phys p = x),
      ∃ σ > 0, ∀ (i : I) (a₀ s₀ k : ℝ) (y : Space) (l r A B : ℝ),
        0 < k → k ≤ C →
        OldRestartBracket u.sol (R i) (T i) ell a₀ s₀ k y l r A B d δ γ →
        ∀ h ∈ Ioc 0 σ,
        let p := fun x => event (a₀+(s₀+h)*k) (pressureLine y x)
        let P := pressureOnLine u.sol ell (a₀+(s₀+h)*k) y
        (∀ x ∈ Icc l r, p x ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol (p x)) ∧
        (∀ x ∈ Ioo l r, γ/2 ≤ deriv P x) ∧
        ∀ v ∈ Icc A B, ∃! x, x ∈ Ioo l r ∧ P x = v := by
  obtain ⟨ρ,hρ,hBall,restart⟩ := uniform_attached_pressure_roots
  refine ⟨ρ,hρ,hBall,?_⟩
  intro I K datum u hu c a b d H D₀ m M δ γ C ha hab hd hH hD hm hδ hγ hC ell R T
    geom heightWords core exterior outerReg cover
  obtain ⟨E,hE,g,hDat,_⟩ := covered_cut_budget u c a b d ρ H D₀ m M ha hab hρ.le hBall
    hH hD hm R T geom heightWords core exterior outerReg cover
  obtain ⟨σ,hσ,hStep⟩ := restart u hu E d δ γ C hE hd hδ hγ hC ell R T g hDat
  refine ⟨σ,hσ,?_⟩
  intro i a₀ s₀ k y l r A B hk hkC h
  have hline : Differentiable ℝ (pressureLine y) :=
    (differentiable_const (c := y)).add (differentiable_id.smul_const _)
  have same := attach_datum_old_pressure u (hDat i) ell (pressureLine y)
    (a₀+s₀*k) l r hd h.width hline h.flat
  have hL : ell (g i (pressureLine y l)) ≤ A-δ :=
    ((same.1 (left_mem_Icc.mpr h.width.le)).le).trans h.leftRoom
  have hR : B+δ ≤ ell (g i (pressureLine y r)) :=
    h.rightRoom.trans ((same.1 (right_mem_Icc.mpr h.width.le)).ge)
  have hD' (x : ℝ) (hx : x ∈ Icc l r) :
      γ ≤ deriv (fun x => ell (g i (pressureLine y x))) x :=
    (h.slope x hx).trans (same.2 hx).ge
  exact hStep i a₀ s₀ k y l r A B h.width hk hkC h.flat hL hR hD'

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.covered_old_pressure_restart
