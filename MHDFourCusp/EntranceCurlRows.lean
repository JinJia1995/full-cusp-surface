import MHDFourCusp.EntranceCurlDivergence
import MHDFourCusp.PressureOperator

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Column

/-- Extract the two frozen reductions from the physical pressure operator.
The row residual is the actual rowError, not a source defined by subtraction
from the desired identities. The differentiated column may have nonzero curls. -/
theorem tested_frozen_rows (q : PressureRows.Chart) (p : Point)
    (X : Dir (Fin 2) → TimeData) (hv : q.Valid p) :
    let c := Top.c q p
    let e := StripNorm.rowError c X
    let w := fun (i j : Fin 2) => (X (.y i)).w j - (X (.y j)).w i
    c.JL (fun j => c.Z (X j)) =
      (c.M (e.v + ∑ i, c.C i (e.compat i)) + c.J • (∑ i, c.C i (c.ehat e i))) +
      testedCurlZ q p (normalCurl X) (transverseCurlK X) w ∧
    ∀ i, c.JL (fun j => Corrected.B c (X j) i) =
      (c.J • c.ehat e i + c.M (e.compat i) - e.k i • c.R) +
      testedCurlB q p (normalCurl X) (transverseCurlK X) i := by
  let c := Top.c q p
  let e := StripNorm.rowError c X
  have hR : c.M c.R = 0 := hv.base.eigen
  have hRi (i : Fin 2) : c.M (c.Ri i) = c.C i c.R := (hv.slope i).2
  obtain ⟨hmatchZ,hmatchB⟩ := tested_curl_vectors_eq q p X
  constructor
  · rw [hmatchZ]
    exact clock_Z_curl_contraction c X e hR hRi
      (clock_red1_with_curl c X e rfl (fun _ => rfl))
      (fun i => clock_red2_with_curl c X e i rfl rfl)
  · intro i
    rw [hmatchB i]
    exact clock_B_curl_contraction c X e i hRi
      (clock_Y_with_curl c X e i rfl rfl rfl)
      (clock_frozen_slope_from_k c X e i hv.positive hR rfl)

end MHDFourCusp.MHD.PressureWord.Recovery.Product


namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db)
open Divergence (dt)
open PressureEnergy (Dir Graph)
open Recovery.Product
open scoped ContDiff

/-- Same-word divergence in terms of the actual five pressure-row residuals. -/
theorem entrance_word_divergence_rows (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0) (hgb : D db g x = 0)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hH : (base q).Smooth (entranceWordColumn q t d₀ g α) (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let H := entranceWordColumn q t d₀ g α
    let X := Graph.diff H p
    let b := (base q).curve H p
    let S := (base q).S p
    let δ := (base q).change p
    let c₀ := c q p
    let e := StripNorm.rowError c₀ X
    let RZ := c₀.M (e.v + ∑ i, c₀.C i (e.compat i)) + c₀.J • (∑ i, c₀.C i (c₀.ehat e i))
    let RB := fun i => c₀.J • c₀.ehat e i + c₀.M (e.compat i) - e.k i • c₀.R
    let Z := (base q).Z H p
    let B := Corrected.B c₀ (H p)
    let F := columnCurrent q H
    let U := testedCurlZ q p (normalCurl X) (transverseCurlK X)
      (fun i j => (X (.y i)).w j - (X (.y j)).w i)
    let V := testedCurlB q p (normalCurl X) (transverseCurlK X)
    D dt (fun y => F .t (affineClock t d₀ g y) -
      ∑ i : Axis, (t y * D (dy i) g y) * F (.y i) (affineClock t d₀ g y)) x +
    D db (fun y => g y * F .a (affineClock t d₀ g y)) x +
    (∑ i : Axis, D (dy i) (fun y => g y * F (.y i) (affineClock t d₀ g y)) x) =
      g x * (2 * A q p Z (RZ + c₀.JL (fun j => c₀.T (H p) (δ j))) +
        (∑ i, 2 * A q p (B i) (RB i - ((H p).k i / c₀.J) •
          Corrected.bracket c₀ (fun j => (δ j).V) (dR q p) (dJ q p))) +
        ColumnFlux.defect b S Z + ∑ i, ColumnFlux.defect b S (B i)) +
      (2 * g x * (A q p Z U + ∑ i, A q p (B i) (V i))) := by
  let p := affineClock t d₀ g x
  let H := entranceWordColumn q t d₀ g α
  let X := Graph.diff H p
  let c₀ := c q p
  let e := StripNorm.rowError c₀ X
  have hR : c₀.M c₀.R = 0 := h.valid.base.eigen
  have hh := Recovery.Product.tested_frozen_rows q p X h.valid
  exact entrance_word_divergence_split q t d₀ g x α ht hb hy hg h0 hgb h hH hR
    (c₀.M (e.v + ∑ i, c₀.C i (e.compat i)) + c₀.J • (∑ i, c₀.C i (c₀.ehat e i)))
    (fun i => c₀.J • c₀.ehat e i + c₀.M (e.compat i) - e.k i • c₀.R) hh.1 hh.2

end MHDFourCusp.MHD.PressureWord.Top
