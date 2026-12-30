import MHDFourCusp.PressureLeibniz
import Assemble

/-!
# Local composition on an actual chart

The graph need only be smooth at the evaluation point. To put the
derivative word into the order used in the iterated differential we
commute evaluation at a fixed vector through the shorter word.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Products
open Cusp Chain Weights Set
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Point} {α : Word}
  {q : Point → E} {f : E → F} {N : ℕ} {m B A r : ℝ}

theorem unpacked {n : ℕ} (v : Fin n → Index) (h : ContDiffAt ℝ ∞ q x) :
    jet (unpack v) q x = iteratedFDeriv ℝ n q x (Cartesian.e ∘ v) := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih =>
    have hd := h.fderiv_right (m := ∞) (by simp)
    let L := ContinuousLinearMap.apply ℝ E (Cartesian.e (v (Fin.last n)))
    rw [unpack,jet_cons, iteratedFDeriv_succ_apply_right]
    exact (jet_linear hd L (unpack (Fin.init v))).trans
      (congrArg L (ih (Fin.init v) hd))

theorem partition (α : Word) (hq : ContDiffAt ℝ ∞ q x)
    (hf : ContDiffAt ℝ ∞ f (q x)) :
    jet α (f ∘ q) x = ∑ c : OrderedFinpartition α.length,
      iteratedFDeriv ℝ c.length f (q x) (fun i => jet (block α c i) q x) := by
  have hl := unpacked (slots α) (hf.comp x hq)
  rw [unpack_slots] at hl
  rw [hl,iteratedFDeriv_comp hf hq (i := α.length)
    (WithTop.coe_le_coe.mpr (le_top : (α.length : ℕ∞) ≤ ⊤))]
  unfold FormalMultilinearSeries.taylorComp
  rw [ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply,ftaylorSeries,block,
    fun v => unpacked v hq]
  rfl

def power (α : Word) := b (s₀ 3) α.length (α.count none)

def loss (α : Word) := b (s₀ 3) (α.length + (sob 3 : ℝ)) (α.count none) + 1/2

/-- A high supremum factor can spend one tenth of a spacing power.
On the short trial strip this absorbs the inverse amplitude from
passing from scaled density to the ordinary direct energy. -/
def highLoss (α : Word) := loss α + 1/10

/-- Supremum inputs for factors that are not kept in the energy.
No derivative of order N−1 or N is requested in the second field. -/
structure Sup (N : ℕ) (m B : ℝ) (q : Point → E) (x : Point) : Prop where
  one : 1 ≤ B
  low : ∀ β : Word, 0 < β.length → β.length < 7 * sob 3 → β.length ≤ N →
    ‖jet β q x‖ ≤ B
  high : ∀ β : Word, 7 * sob 3 ≤ β.length → β.length + sob 3 ≤ N →
    ‖jet β q x‖ ≤ B * m ^ (-highLoss β)

/-- r will be √J and A the square root of one plus the sum of the
ordinary weighted densities at x. -/
structure Major (N : ℕ) (m B r A : ℝ) (q : Point → E) (x : Point) : Prop extends
    Sup N m B q x where
  pos : 0 < m
  small : m ≤ 1
  weight : 0 ≤ r
  unit : r ≤ 1
  base : 1 ≤ A
  field : ∀ β : Word, 0 < β.length → β.length ≤ N → m ^ power β * r * ‖jet β q x‖ ≤ A

end MHDFourCusp.MHD.PressureWord.Products
end
