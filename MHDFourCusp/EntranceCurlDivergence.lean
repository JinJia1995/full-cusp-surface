import MHDFourCusp.RestoreCurledDerivatives
import MHDFourCusp.TiltedAffineColumn

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db)
open Divergence (dt)
open PressureEnergy (Dir Col Graph)
open Recovery.Product
open scoped ContDiff

theorem entrance_word_divergence_split (q : Chart)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0) (hgb : D db g x = 0)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hH : (base q).Smooth (entranceWordColumn q t d₀ g α) (affineClock t d₀ g x))
    (hR : (c q (affineClock t d₀ g x)).M (c q (affineClock t d₀ g x)).R = 0)
    (RZ : State) (RB : Fin 2 → State)
    (hZ : let p := affineClock t d₀ g x
          let X := Graph.diff (entranceWordColumn q t d₀ g α) p
          (c q p).JL (fun j => (c q p).Z (X j)) =
            RZ + testedCurlZ q p (normalCurl X) (transverseCurlK X)
              (fun i j => (X (.y i)).w j - (X (.y j)).w i))
    (hB : let p := affineClock t d₀ g x
          let X := Graph.diff (entranceWordColumn q t d₀ g α) p
          ∀ i, (c q p).JL (fun j => Corrected.B (c q p) (X j) i) =
            RB i + testedCurlB q p (normalCurl X) (transverseCurlK X) i) :
    let p := affineClock t d₀ g x
    let H := entranceWordColumn q t d₀ g α
    let X := Graph.diff H p
    let b := (base q).curve H p
    let S := (base q).S p
    let δ := (base q).change p
    let c₀ := c q p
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
  let δ := (base q).change p
  let c₀ := c q p
  let b := (base q).curve H p
  obtain ⟨hz,hb'⟩ := restore_curled_column_derivatives c₀ (H p) X δ b (dR q p) (dJ q p)
    h.valid.positive hR hH.realizes
    (fun j => (PressureEnergy.along_line (h.valid.R_D 0).diff j).hasDerivAt)
    (fun j => (PressureEnergy.along_line (h.valid.J_D 0).diff j).hasDerivAt)
  have hbal := actual_affine_clock_column_balance q H t d₀ g x ht hb hy hg h0 hgb h hH
  dsimp only [p,H,X,δ,c₀,b] at hz hb' hZ hB hbal ⊢
  refine hbal.trans ?_
  rw [hz,hZ]
  simp_rw [hb',hB,sub_eq_add_neg,map_add,map_neg,mul_add,Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  ring
end MHDFourCusp.MHD.PressureWord.Top
