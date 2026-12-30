import MHDFourCusp.GeneralEntranceAngular
import MHDFourCusp.GeneralEntrancePrincipal
import MHDFourCusp.SmallCoefficient
import MHDFourCusp.GeneralFlowMaterial

/-!
# The first derivative hypotheses in physical pressure units
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryLow) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Eigen)
open PressureWord.SmallCoefficient (Low)
open PressureWord.Top.Joint.Cut (fieldDistance fieldDistance_le)
variable {e : Eigen} {u : State} {r : ℝ}

theorem packed_smooth (s : Σ₁) (hk : 2 ≤ k) (hn : 54 ≤ n)
    (hJ : 1 < J) {K : Set Args} (he : BranchOn i e K) (h : s.Both K) :
    ContDiffAt ℝ ∞ (PressureWord.state (s.chart e)) s.target := by
  have hh := normalized_words (show 0+1 ≤ k by omega) (Nat.zero_le N)
    hn hJ hk he (σ := fun _ : Unit => s) (fun _ => h)
  exact s.unscale_state (hh.1 ())

theorem Window.low (w : Window i e u r) (c : PlaneBounds) (hB : 0 < B) (hJ : 1 < J)
    (hk : 4 ≤ k) (hN : 3 ≤ N) (hn : 105 ≤ n) :
    ∃ D ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      dist (background s.b) u ≤ r/2 →
      dist (s.tiltedArgs s.target) (background s.b,0) ≤ D*ε ∧
      ∀ η ≥ ε, Low (s.chart e) s.target η D := by
  have hk' : 2 ≤ k := by omega
  have hN' : 1 ≤ N := by omega
  obtain ⟨C,hC,dir⟩ := offset_control c i B hJ hk' hN' (show 2 ≤ n by omega)
  obtain ⟨A,hA,ordinary⟩ := uniform_ordinary c B (j := 1) hk' hN' hn hJ hk' w.toBranchOn
  obtain ⟨K,hK,rate⟩ := uniform_rate c i hB hJ hk' hN' (show 3 ≤ n by omega)
  obtain ⟨_,_,angles⟩ := angular_uniform c i B hJ hk hN (show 55 ≤ n by omega)
  let D := max (max A C) (max 1 (K+i.k))
  have ac : A ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have cc : C ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have oc : 1 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have kc : K+i.k ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,hA.trans ac,?_⟩
  filter_upwards [rate,angles,fit_window c i B N hJ hk' (show 2 ≤ n by omega) w.pos]
    with ε slope side fit
  rintro s rfl hb
  have h := fit s rfl u hb
  have g := s.packed_smooth hk' (by omega) hJ w.toBranchOn h
  obtain ⟨lo,weak,_⟩ := ordinary s h
  have pos := s.pos
  refine ⟨(dir s).1.trans (mul_le_mul_of_nonneg_right cc pos.le),?_⟩
  intro η hη
  have ee := mul_le_mul_of_nonneg_left hη (hA.trans ac)
  have ww := mul_le_mul ac (pow_le_pow_left₀ pos.le hη 2) (sq_nonneg _) (hA.trans ac)
  have rows (j : Index) := (dir s).2 j
  have dr (j : Index) :
      let v := PressureWord.gradient (PressureWord.state (s.chart e)) s.target j
      ‖v.1‖ ≤ D*η ∧ ‖v.2.1.2‖ ≤ D*η := by
    have b := (rows j).trans ((mul_le_mul_of_nonneg_right cc pos.le).trans ee)
    rw [s.offset_step g,Prod.norm_def,max_le_iff] at b
    exact b
  refine ⟨(weak [] (by decide)).trans ww,fun j => (dr j).1,fun j => (dr j).2,
    fun j => (weak [j] le_rfl).trans ww,?_,?_⟩
  · rw [s.spacing_step g]
    exact (lo.position [normalIndex,normalIndex] le_rfl (by decide)).trans ac
  intro j hj
  rw [s.spacing_step g]
  apply le_trans _ ee
  cases j with
  | none =>
    have bound := abs_sub (step none s.thickness s.target + s.ε*i.k) (s.ε*i.k)
    rw [add_sub_cancel_right,abs_of_pos (mul_pos pos i.k_pos)] at bound
    apply bound.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right kc pos.le)
    rw [add_mul,mul_comm i.k]
    exact add_le_add ((slope s rfl).trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one pos.le s.unit (by decide)) hK)) le_rfl
  | some z =>
    cases z using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ v =>
      exact ((side s rfl e).angles v [] (by decide)).trans
        (mul_le_mul oc (pow_le_of_le_one pos.le s.unit (by decide))
          (pow_pos pos _).le (hA.trans ac))

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.packed_smooth
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Window.low
