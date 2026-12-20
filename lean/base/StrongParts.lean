import Mathlib.Analysis.InnerProductSpace.Calculus
import CartesianAxes
import TraceNeighborhood

/-!
# Integration by parts for spatial differences on a time slice

Put a single scalar product in the flux component indexed by the last
letter of the spatial word. On the transverse faces, periodicity gives
equal fluxes. On the two longitudinal faces, equality of the traces in
the open exterior gives equality of all spatial derivatives. We only
use the traces at the chosen time.
-/
namespace Cusp.Cartesian
open Set MeasureTheory Strip SimpleWave StripNorm Chain
open scoped ContDiff InnerProductSpace

variable {n : ℕ} {R r t : ℝ} {period : Fin n → ℝ}

/-- If the two traces in direction j agree, the integral of the
derivative in that direction vanishes. -/
theorem strong_coordinate (hp : ∀ i, 0 < period i) {a : ℝ} (ha : 0 < a)
    (j : Fin (n+1)) (φ : Space n → ℝ) (hφ : ContDiff ℝ 1 φ)
    (faces : ∀ z w : Icc (lower a) (upper a period),
      cellPair (lower a) (upper a period) j z w →
      φ (Axes.origin e none t + spatial n z.val) = φ (Axes.origin e none t + spatial n w.val)) :
    (∫ z, directional e (some j) φ (Axes.origin e none t + spatial n z.val)
      ∂Cell.cellVolume (lower a) (upper a period)) = 0 := by
  let X := fun z : Icc (lower a) (upper a period) => Axes.origin e none t + spatial n z.val
  let G := fun i : Fin (n+1) => if i = j then φ else fun _ => (0 : ℝ)
  have width : (lower a : Point n) ≤ upper a period :=
    fun i => sub_nonneg.mp ((axes ha period hp).positive.le.trans ((axes ha period hp).fits i))
  have smooth (i z) : ContDiffAt ℝ 1 (G i) (X z) := by
    unfold G
    split
    · exact hφ.contDiffAt
    · exact contDiffAt_const
  have same (i z w) (pair : cellPair (lower a) (upper a period) i z w) :
      G i (X z) = G i (X w) := by
    by_cases hi : i = j
    · subst i
      rw [show G j = φ from if_pos rfl]
      exact faces z w pair
    · simp [G,hi]
  have zero := Reg.flux_zero (X := X) (F := G) (o := Axes.origin e none t)
    (e := e) (σ := some) (L := spatial n) width (fun _ => rfl) spatial_single smooth same
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) zero
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [G,if_pos rfl,X]
  · intro i _ hi
    simp [G,hi,directional]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U V : Space n → E}

set_option maxHeartbeats 1800000 in
/-- At a pair of opposite faces the spatial derivative of U − V agrees
even when U and V separately have different longitudinal end states. -/
theorem strong_parts_pair (hr : 0 < R) (hp : ∀ i, 0 < period i)
    {a : ℝ} (ha : 0 < a) (gap : r < a) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (pU : ∀ i, Function.Periodic U ((axes hr period hp).period i))
    (pV : ∀ i, Function.Periodic V ((axes hr period hp).period i))
    (exterior : ∀ x, time n x = t → r < |longitudinal n x| → U x = V x)
    (α : List (Index n)) (hα : none ∉ α) (j : Fin (n+1))
    (z w : Icc (lower a) (upper a period)) (pair : cellPair (lower a) (upper a period) j z w) :
    mixed e α (U-V) (Axes.origin e none t + spatial n z.val) =
      mixed e α (U-V) (Axes.origin e none t + spatial n w.val) := by
  let X := fun q : Icc (lower a) (upper a period) => Axes.origin e none t + spatial n q.val
  change mixed e α (U-V) (X z) = mixed e α (U-V) (X w)
  unfold cellPair at pair
  cases j using Fin.cases with
  | zero =>
    have same (x : Space n) (hx : time n x = t) (far : longitudinal n x ∉ Icc (-r) r) :
        U x = V x := exterior x hx (lt_of_not_ge fun h => far (abs_le.mp h))
    have vanish (q : Icc (lower a) (upper a period)) (hq : |q.val 0| = a) :
        mixed e α (U-V) (X q) = 0 := by
      have loc : time n (X q) = t ∧ longitudinal n (X q) = q.val 0 :=
        (axes ha period hp).at_point t q
      have far : longitudinal n (X q) ∉ Icc (-r) r := by
        intro inside
        have bound := abs_le.mpr inside
        rw [loc.2,hq] at bound
        exact (not_le_of_gt gap) bound
      have eq := Reg.trace_exterior (axes ha period hp) hU hV same α hα _ loc.1 far
      rw [mixed_sub e α hU hV,Pi.sub_apply,eq,sub_self]
    have shift : w.val 0 = z.val 0 + (a - -a) := by
      rw [pair]
      simp [lower,upper]
    have left : -a ≤ z.val 0 := z.property.1 0
    have right : w.val 0 ≤ a := w.property.2 0
    have hz : z.val 0 = -a := by linarith only [shift,left,right]
    have hw : w.val 0 = a := by linarith only [shift,left,right]
    exact (vanish z (by rw [hz,abs_neg,abs_of_pos ha])).trans
      (vanish w (by rw [hw,abs_of_pos ha])).symm
  | succ i =>
    have shift : X w = X z + (axes hr period hp).period i := by
      unfold X
      rw [pair,map_add,map_smul,spatial_single,axes_period,add_assoc]
      simp [lower,upper]
    have per : Function.Periodic (U-V) ((axes hr period hp).period i) :=
      fun x => congrArg₂ (· - ·) (pU i x) (pV i x)
    rw [shift,Reg.level_periodic_word per]

set_option maxHeartbeats 2400000 in
/-- Move one spatial derivative from the first factor to the second.
The order of all earlier letters in the word stays fixed. -/
theorem strong_parts (hr : 0 < R) (hp : ∀ i, 0 < period i) (a : ℝ) (ha : 0 < a)
    (gap : r < a) (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (pU : ∀ i, Function.Periodic U ((axes hr period hp).period i))
    (pV : ∀ i, Function.Periodic V ((axes hr period hp).period i))
    (exterior : ∀ x, time n x = t → r < |longitudinal n x| → U x = V x)
    (α : List (Index n)) (hα : none ∉ α) (j : Fin (n+1)) :
    let F := fun (β : List (Index n)) (z : Icc (lower a) (upper a period)) =>
      mixed e β U (Axes.origin e none t + spatial n z.val) -
        mixed e β V (Axes.origin e none t + spatial n z.val)
    (∫ z, ‖F (α ++ [some j]) z‖ ^ 2 ∂Cell.cellVolume (lower a) (upper a period)) +
    (∫ z, ⟪F α z, F (α ++ [some j,some j]) z⟫_ℝ ∂Cell.cellVolume (lower a) (upper a period)) = 0 := by
  intro F
  let X := fun z : Icc (lower a) (upper a period) => Axes.origin e none t + spatial n z.val
  let W := fun β => mixed e β (U-V)
  let φ := fun x => ⟪W α x, W (α ++ [some j]) x⟫_ℝ
  have hX : Continuous X := continuous_const.add ((spatial n).continuous.comp continuous_subtype_val)
  have smooth (β) : ContDiff ℝ ∞ (W β) := Embedding.mixed_smooth e β (hU.sub hV)
  have hφ : ContDiff ℝ 1 φ :=
    ((smooth α).inner ℝ (smooth (α ++ [some j]))).of_le (by simp)
  have faces (z w) (pair : cellPair (lower a) (upper a period) j z w) :
      φ (X z) = φ (X w) := by
    have matchWord (β : List (Index n)) (hβ : none ∉ β) : W β (X z) = W β (X w) :=
      strong_parts_pair hr hp ha gap hU hV pU pV exterior β hβ j z w pair
    unfold φ
    rw [matchWord α hα,matchWord (α ++ [some j]) (by simp [hα])]
  have balance := strong_coordinate hp ha j φ hφ faces
  have identify (β z) : W β (X z) = F β z := by
    simp only [W,mixed_sub e β hU hV,Pi.sub_apply,X,F]
  have cont (β) : Continuous (F β) := by
    rw [show F β = W β ∘ X from funext fun z => (identify β z).symm]
    exact (smooth β).continuous.comp hX
  have derivative (β x) : fderiv ℝ (W β) x (e (some j)) = W (β ++ [some j]) x := by
    unfold W
    rw [Embedding.mixed_append]
    rfl
  let m := Cell.cellVolume (lower a) (upper a period)
  have ia := Spatial.integrable_slice m ((cont (α ++ [some j])).norm.pow 2)
  have ib := Spatial.integrable_slice m ((cont α).inner (cont (α ++ [some j,some j])))
  rw [← integral_add ia ib]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) balance
  change _ = fderiv ℝ φ (X z) (e (some j))
  unfold φ
  rw [fderiv_inner_apply ℝ ((smooth α).differentiable (by simp) (X z))
      ((smooth (α ++ [some j])).differentiable (by simp) (X z)),
    derivative,derivative,List.append_assoc,real_inner_self_eq_norm_sq,identify,identify,identify]
  exact add_comm _ _

end Cusp.Cartesian
