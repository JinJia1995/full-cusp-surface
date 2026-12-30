import MHDFourCusp.EntranceForcing
import MHDFourCusp.RecoveryTwoRows

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open scoped ContDiff

/-- The residual-state gauge survives every pulled differential word.
This uses the equation of the actual chart on a germ, not an assumption
on the pulled jet. -/
theorem entrance_pull_gaugeV (q : Chart) (F : Point → Point) (x : Point)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hv : ∀ᶠ y in 𝓝 x, q.Valid (F y)) (β : Word) :
    q.e.ℓ ((jet β (state q ∘ F) x).2.2.1) = 0 := by
  have hzero : ∀ᶠ y in 𝓝 x, q.e.ℓ (residual ((state q ∘ F) y)) = 0 :=
    hv.mono fun y hy => hy.base.residual
  exact (jet_linear hz (q.e.ℓ.comp residual) β).symm.trans
    ((jet_congr (g := fun _ => (0:ℝ)) hzero β).self_of_nhds.trans (jet_zero β))

/-- Invert the pressure normal row after commuting by the lower word
β on the actual tilted solution. The input source is that word's exact
commuted row. The normal derivative is unchanged by the clock. -/
theorem entrance_tilted_normal_recover
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (β : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hgv : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun z => t z * D (dy i) g z) x)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hL : DifferentiableAt ℝ (nativeAffineWord t d₀ g β (state q)) (affineClock t d₀ g x))
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hβ : 2 ≤ β.length)
    (gap : Normal.Gap (Top.c q (affineClock t d₀ g x))) :
    let F := affineClock t d₀ g
    let p := F x
    let z := state q ∘ F
    let H := Top.entranceWordColumn q t d₀ g β
    let P := entrancePressureOperator q t d₀ g
    let X := PressureEnergy.Graph.diff H p
    let E := extract (jet β (forcing q.e ∘ z) x - jet β P x (gradient z x) -
      β.count none • step none P x (Pi.single none (jet β z x)) -
      clockOther β P z x - interior 2 β P (gradient z) x)
    (gradient (jet β z) x normalIndex).2.2 =
      Recovery.solve (Top.c q p)
        (q.J p • Recovery.tangent X,Recovery.geometry X,E.v,E.compat) := by
  intro F p z H P X E
  have hrow : StripNorm.rowError (Top.c q p) X = E :=
    entrance_commuted_rows_actual q t d₀ g x β ht hb hy hg hgv ha hv hInv hL h hq hβ
  obtain ⟨hd,h0,hgb,hn⟩ := hg.self_of_nhds
  let f := nativeAffineWord t d₀ g β (state q)
  have hstep := native_affine_word_steps t d₀ g β x (state q) (0 : Axis)
    ht hb (hy 0) hd h0 hgb hInv hL
  have htime : X .t = StripNorm.column ((g x)⁻¹ • gradient (jet β z) x none) := by
    change PressureEnergy.Graph.diff (fun y => StripNorm.column (f y)) p .t = _
    rw [column_diff hL]
    exact congrArg StripNorm.column hstep.1
  have hnormal : X .a = StripNorm.column (gradient (jet β z) x normalIndex) := by
    change PressureEnergy.Graph.diff (fun y => StripNorm.column (f y)) p .a = _
    rw [column_diff hL]
    exact congrArg StripNorm.column hstep.2.1
  have hG (i : Index) : q.e.ℓ ((gradient (jet β z) x i).2.2.1) = 0 := by
    change q.e.ℓ ((jet [] (step i (jet β z)) x).2.2.1) = 0
    change q.e.ℓ ((step i (jet β z) x).2.2.1) = 0
    have hw : step i (jet β z) x = jet (i :: β) z x := by
      rw [jet_cons,commute hq]
    rw [hw]
    exact entrance_pull_gaugeV q F x hq hv _
  have hT : (Top.c q p).ℓ (X .t).v = 0 := by
    rw [htime]
    change q.e.ℓ ((g x)⁻¹ • (gradient (jet β z) x none).2.2.1) = 0
    rw [map_smul,hG,smul_zero]
  have hA : (Top.c q p).ℓ (X .a).v = 0 := by
    rw [hnormal]
    exact hG normalIndex
  have he := Recovery.recovered_two_rows gap (e := StripNorm.rowError (Top.c q p) X)
    rfl (fun _ => rfl) (fun i => (h.valid.slope i).1) hT hA
  rw [hrow] at he
  simpa only [hnormal] using he

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_tilted_normal_recover
