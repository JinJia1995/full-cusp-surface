import MHDFourCusp.TiltedCollarFold
import MHDFourCusp.TiltedCollarRescale
import MHDFourCusp.TiltedCollarDecode
import MHDFourCusp.CollarNormalizedSlice

/-!
# From genuine microball data to the normalized local solver

The solver sees the folded, augmented initial data. Its full trace
must match the actual data only within the central half-ball. In
particular this construction never assumes physical periodicity at
the much shorter period of the decoded problem.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp FullShear Set Filter Topology Cartesian LocalConstruction
open Fiber (atLabel)
open Fiber.CollarInverse (augment augPrice augPrice_nonneg normalized)
open Terminal.EntranceCell (normalizedSlice)
open Divergence (Field dt)
open scoped ContDiff
local notation "Y" => Strip.Point 2
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Y))

variable {m L : ℕ} {ε B : ℝ} {x : Y} {f : Y → State}

def foldedData (f : Y → State) (x : Y) (L : ℕ) : Field :=
  fun z => f (x+(L:ℝ)⁻¹ • fold (spaceProj 2 z))

def Ready (m : ℕ) (B ε : ℝ) (L : ℕ) (x : Y) (f : Y → State) : Prop :=
  ∀ z : Y, ‖z‖ ≤ 2 →
    let g := normalized ε (L:ℝ)⁻¹ x MHD.rest f
    ContDiffAt ℝ ∞ g z ∧ ∀ n : ℕ, n ≤ m → ‖iteratedFDeriv ℝ n g z‖ ≤ B

theorem projected (t : ℝ) (x : Y) : spaceProj 2 (atLabel t x) = x := by
  funext i
  simp [spaceProj,atLabel,dt,e]

theorem instant (t : ℝ) (x : Y) : time 2 (atLabel t x) = t := by
  simp [time,atLabel,dt,e]

theorem space_axis (t : ℝ) (x : Y) : Cartesian.longitudinal 2 (atLabel t x) = x 0 := by
  simp [Cartesian.longitudinal,atLabel,dt,e]

theorem blown_spatial (s : ℝ) (p : Point) (x : Y) (L : ℕ) :
    spaceProj 2 (blow (atLabel s x) L p) = (L:ℝ) • (spaceProj 2 p-x) := by
  rw [blow,map_smul,map_sub,projected]

theorem blown_time (s : ℝ) (p : Point) (x : Y) (L : ℕ) :
    time 2 (blow (atLabel s x) L p) = (L:ℝ) * (time 2 p-s) := by
  rw [blow,map_smul,map_sub,instant,smul_eq_mul]

theorem blown_long (s : ℝ) (p : Point) (x : Y) (L : ℕ) :
    Cartesian.longitudinal 2 (blow (atLabel s x) L p) =
      (L:ℝ) * (Cartesian.longitudinal 2 p-x 0) := by
  rw [blow,map_smul,map_sub,space_axis,smul_eq_mul]

theorem central_trace (hL : 0 < (L:ℝ)) (f : Y → State) (s : ℝ) {p : Point}
    (hp : ‖spaceProj 2 p-x‖ < (L:ℝ)⁻¹/2) :
    foldedData f x L (blow (atLabel s x) L p) = f (spaceProj 2 p) := by
  have h : ‖(L:ℝ) • (spaceProj 2 p-x)‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hL]
    refine (mul_le_mul_of_nonneg_left hp.le hL.le).trans_eq ?_
    rw [← mul_div_assoc,mul_inv_cancel₀ hL.ne']
  rw [foldedData,blown_spatial,fold_id h,inv_smul_smul₀ hL.ne',add_sub_cancel]

private theorem normalized_eq (ε : ℝ) (f : Y → State) (x : Y) (L : ℕ) :
    normalizedSlice 0 0 ε (foldedData f x L) =
      (fun y => Aug.pair (normalized ε (L:ℝ)⁻¹ x MHD.rest f y) ε) ∘ fold := by
  funext z
  have pr : spaceProj 2 (centerJoin 0 0 z) = z := by
    rw [centerJoin,zero_smul,add_zero,nativeJoin_spatial,zero_smul,zero_add,spaceProj_spatial]
  simp only [normalizedSlice,foldedData,pr,Function.comp_apply,normalized]

theorem folded_budget (hB : 0 ≤ B) (m : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ (ε : ℝ) (L : ℕ) (x : Y) (f : Y → State), ε ∈ Ioc (0:ℝ) 1 →
      Ready m B ε L x f →
      let u := normalizedSlice 0 0 ε (foldedData f x L)
      ContDiff ℝ ∞ u ∧ (∀ z, ∀ β : List (Fin 3), β.length ≤ m → ‖Chain.mixed ax β u z‖ ≤ A) ∧
      (∀ i : Fin 3, Function.Periodic u ((2*Real.pi) • ax i)) ∧
      (∀ z, ‖Aug.physical (u z)‖ ≤ B) := by
  obtain ⟨A,hA,ext⟩ := fold_words (E := CollarScaled.Aux) m (augPrice B) (augPrice_nonneg hB)
  refine ⟨A,hA,?_⟩
  intro ε L x f he h u
  have eq := normalized_eq ε f x L
  dsimp only [u]
  rw [eq]
  let g := normalized ε (L:ℝ)⁻¹ x MHD.rest f
  have data (z : Y) (hz : ‖z‖ ≤ 2) := augment he.1 he.2 (h z hz).1 (h z hz).2
  obtain ⟨sm,bd⟩ := ext (fun y => Aug.pair (g y) ε) (fun z hz =>
    ⟨(data z hz).1,(data z hz).2.1⟩)
  refine ⟨sm,bd,fun j z => ?_,fun z => (data (fold z) ?_).2.2⟩
  · simp only [Function.comp_apply,fold_period j z]
  · have hx := fold_mem z
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact hx.le

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.folded_budget
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.central_trace
