import Solved
import BasisRows
import Jets
import Rough
import Localize

/-!
# The scalar identity on a neighborhood of a point

The reference contributes neither a state derivative nor a source.
The difference of spacings is left intact. Equality on an open set
is needed because the estimate differentiates the identity before
restricting it to the chosen slice.
-/
namespace Cusp.NormalRows
open Column Normal Frame
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ}
  {c : Q ι E → Coeff ι E} {m : Q ι E → Model ι E}
  {u v : D → Q ι E} {x : D}

/-- Equations on the original graph, before solving for the label derivative. -/
structure OnGraph (e : κ → D) (t a : κ) (y : ι → κ) (c : Q ι E → Coeff ι E)
    (m : Q ι E → Model ι E) (u v : D → Q ι E) (x : D) : Prop where
  inputs : FromGraph.Inputs e y c m u v x
  raw : Normal.Raw (c (u x)) (m (u x))
    (FromGraph.jet e t a y (fun z => (c (u z)).σ) u v x)
  unit : (c (u x)).ℓ (c (u x)).R = 1
  refV : (c (v x)).V = 0
  refW : ∀ i, (m (v x)).W i = 0

variable (L : State ι E →L[ℝ] ℝ)

set_option maxHeartbeats 1000000 in
theorem OnGraph.point (h : OnGraph e t a y c m u v x) (g : (lift (c (u x))).IsInvertible)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    Commutator.directional e a (((L.comp (H ι E)) ∘ u) - ((L.comp (H ι E)) ∘ v)) x =
      (((forcing c m L ∘ u) - (forcing c m L ∘ v)) + Difference.row e (dir t y)
        (Composition.entries (entry c L) u)
        (Composition.components component u - Composition.components component v)) x := by
  obtain ⟨b,hb⟩ := h.inputs.traces t a
  have he := solved h.unit g h.raw b hb
  have hl := congrArg L he
  rw [map_add] at hl
  change L (H ι E (Chain.mixed e [a] (u-v) x)) =
    L ((c (u x)).J • (timeOp (c (u x)) (H ι E (Chain.mixed e [t] (u-v) x)) +
      ∑ i, spaceOp (c (u x)) i (H ι E (Chain.mixed e [y i] (u-v) x))) +
      ∑ i, geomOp (c (u x)) i (G ι E (Chain.mixed e [y i] (u-v) x))) +
    forcing c m L (u x) at hl
  rw [expand L e t y (u x) x hu hv, add_comm] at hl
  have hp : ((L.comp (H ι E)) ∘ u) - ((L.comp (H ι E)) ∘ v) = (L.comp (H ι E)) ∘ (u-v) :=
    funext fun z => (map_sub (L.comp (H ι E)) (u z) (v z)).symm
  rw [hp, Pi.add_apply, Pi.sub_apply, Function.comp_apply, Function.comp_apply,
    forcing_zero L h.refV h.refW, sub_zero, Difference.row, Finset.sum_apply]
  change Chain.mixed e [a] ((L.comp (H ι E)) ∘ (u-v)) x = _
  rw [Composition.mixed_projection e [a] (q := u-v) (hu.sub hv)]
  exact hl

variable {K : Set (Q ι E)} {A : Index ι E → Q ι E → ℝ} {f : Q ι E → ℝ}

set_option maxHeartbeats 1000000 in
theorem equation (h : ∀ᶠ w in 𝓝 x, OnGraph e t a y c m u v w)
    (hg : ∀ᶠ w in 𝓝 x, (lift (c (u w))).IsInvertible) (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hx : u x ∈ K) (hy : v x ∈ K)
    (ha : ∀ j z, z ∈ K → A j =ᶠ[𝓝 z] entry c L j)
    (hf : ∀ z ∈ K, f =ᶠ[𝓝 z] forcing c m L) :
    Commutator.directional e a (((L.comp (H ι E)) ∘ u) - ((L.comp (H ι E)) ∘ v)) =ᶠ[𝓝 x]
      ((f ∘ u) - (f ∘ v)) + Difference.row e (dir t y) (Composition.entries A u)
        (Composition.components component u - Composition.components component v) := by
  have he : ∀ᶠ w in 𝓝 x, ∀ j, A j (u w) = entry c L j (u w) :=
    Filter.eventually_all.mpr (fun j => Localize.along hu.continuous.continuousAt hx (ha j))
  filter_upwards [h,hg,he,Localize.along hu.continuous.continuousAt hx hf,
    Localize.along hv.continuous.continuousAt hy hf] with w hw gw ew fu fv
  rw [hw.point L gw hu hv]
  simp only [Pi.add_apply, Pi.sub_apply, fu, fv, Difference.row, Finset.sum_apply,
    Pi.mul_apply, Composition.entries, Function.comp_apply, ew]

end
end Cusp.NormalRows
