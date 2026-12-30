import MHDFourCusp.OrderPair
import MHDFourCusp.GeneralTiming

/-!
# The scalar compression test for arbitrary pressure and velocity profiles
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

def pair (P V : ℝ → ℝ) (x : ℝ) : State := acoustic (P x) (V x)

variable {P V : ℝ → ℝ}

theorem pair_plane (hp : ContDiff ℝ ∞ P) (hv : ContDiff ℝ ∞ V)
    (sp : HasCompactSupport P) (sv : HasCompactSupport V) : PlaneProfile (pair P V) := by
  refine ⟨?_,?_,fun x => by simp [pair,acoustic]⟩
  · have eq : pair P V = fun x => P x • acoustic 1 0 + V x • acoustic 0 1 :=
      funext fun _ => acoustic_split _ _
    rw [eq]
    exact (hp.smul contDiff_const).add (hv.smul contDiff_const)
  · have eq : pair P V = P • (fun _ => acoustic 1 0) + V • (fun _ => acoustic 0 1) :=
      funext fun _ => acoustic_split _ _
    rw [eq]
    exact sp.smul_right.add sv.smul_right

def scalarSlope (P V : ℝ → ℝ) (i : Family) (x : ℝ) :=
  row i (deriv P x) (deriv V x)

theorem pair_slope (hp : ContDiff ℝ ∞ P) (hv : ContDiff ℝ ∞ V) (i : Family) :
    compression (background 1) (pair P V) i = scalarSlope P V i := by
  have eq : (fun t => genuine i (background 1) * projection 1 (pair P V) i t) =
      fun t => row i (P t) (V t) := funext fun _ => actual_row _ _ _
  ext x
  have pd := (hp.differentiable (by simp) x).hasDerivAt
  have vd := (hv.differentiable (by simp) x).hasDerivAt
  have dif : DifferentiableAt ℝ (pair P V) x := by
    rw [show pair P V = fun t => P t • acoustic 1 0 + V t • acoustic 0 1 from
      funext fun _ => acoustic_split _ _]
    exact ((pd.smul_const _).add (vd.smul_const _)).differentiableAt
  have der : DifferentiableAt ℝ (projection 1 (pair P V) i) x :=
    (magnetosonicRow i (background 1)).differentiableAt.comp x dif
  have e := (der.hasDerivAt.const_mul (genuine i (background 1))).deriv
  rw [eq] at e
  exact e.symm.trans (((pd.const_mul i.sign).add (vd.const_mul i.speed)).const_mul (weight i)).deriv

theorem pair_minima {a α : Family → ℝ}
    (hp : ContDiff ℝ ∞ P) (hv : ContDiff ℝ ∞ V)
    (sp : HasCompactSupport P) (sv : HasCompactSupport V)
    (hn : ∀ i, scalarSlope P V i (a i) < 0)
    (hm : ∀ i x, x ≠ a i → scalarSlope P V i (a i) < scalarSlope P V i x)
    (hc : ∀ i, 0 < deriv (deriv (scalarSlope P V i)) (a i))
    (ht : ∀ i, α i = 1/(-scalarSlope P V i (a i)))
    (hg : ∀ i j, i ≠ j → 2*|α i-α j| < |i.c*α i-j.c*α j|) :
    InitialTest (background 1) (pair P V) a α := by
  refine ⟨background_oblique one_mem_fields,pair_plane hp hv sp sv,?_,?_,?_,?_,?_,?_⟩
  · intro i; rw [pair_slope hp hv]; exact hn i
  · intro i; rw [pair_slope hp hv]; exact hm i
  · intro i
    rw [pair_slope hp hv]
    have localMin : IsLocalMin (scalarSlope P V i) (a i) := by
      filter_upwards with x
      rcases eq_or_ne x (a i) with rfl|he
      · exact le_rfl
      · exact (hm i x he).le
    exact localMin.deriv_eq_zero
  · intro i; rw [pair_slope hp hv]; exact hc i
  · intro i; rw [pair_slope hp hv]; exact ht i
  · intro i j hij
    change 2*|α i-α j| < |c 1 i*α i-c 1 j*α j|
    rw [c_one,c_one]
    exact hg i j hij

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.pair_plane
#print axioms MHDFourCusp.MHD.General.Prescribed.pair_slope
#print axioms MHDFourCusp.MHD.General.Prescribed.pair_minima
