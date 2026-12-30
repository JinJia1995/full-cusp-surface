import MHDFourCusp.TiltedClockPullback
import MHDFourCusp.PressureLeibniz

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (Axis Eigen Data)
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def clockScalar (g : Point → ℝ) (x : Point) : F →L[ℝ] F :=
  g x • ContinuousLinearMap.id ℝ F

def lowerClock (g : Point → ℝ) (β : Word) (R : Point → F) (x : Point) : F :=
  terms 1 β (clockScalar g) R x

theorem clockScalar_word (g : Point → ℝ) (R : Point → F) (β : Word) {x : Point}
    (hg : ContDiffAt ℝ ∞ g x) (hR : ContDiffAt ℝ ∞ R x) :
    jet β (fun z => g z • R z) x =
      g x • jet β R x + lowerClock g β R x := by
  have hA : ContDiffAt ℝ ∞ (clockScalar (F := F) g) x :=
    hg.smul contDiffAt_const
  change jet β (fun z => clockScalar g z (R z)) x = _
  rw [leibniz hA hR,separate]
  rfl

theorem clockMixed_word {x : Point} (g a : Point → ℝ) (R W : Point → F)
    (i : Index) (α : Word) (hα : none ∈ α)
    (hg : ContDiffAt ℝ ∞ g x) (ha : ContDiffAt ℝ ∞ a x)
    (hR : ContDiffAt ℝ ∞ R x) (hW : ContDiffAt ℝ ∞ W x)
    (hmix : step none W =ᶠ[𝓝 x] fun z => g z • step i R z - a z • step none R z) :
    jet α W x =
      g x • jet (α.erase none) (step i R) x - a x • jet α R x +
        (lowerClock g (α.erase none) (step i R) x +
         lowerClock (fun z => -a z) (α.erase none) (step none R) x) := by
  let β := α.erase none
  have hmix' : step none W =ᶠ[𝓝 x] fun z => g z • step i R z + (-a z) • step none R z :=
    hmix.mono fun _ h => h.trans (by simp only [neg_smul,sub_eq_add_neg])
  have hWR := restore hW hα
  have hRR := restore hR hα
  rw [← hWR, ← hRR]
  change jet β (step none W) x = _
  rw [(jet_congr hmix' β).self_of_nhds]
  rw [jet_add (hg.smul (step_smooth hR i)) (ha.neg.smul (step_smooth hR none))]
  rw [clockScalar_word _ _ _ hg (step_smooth hR i),
    clockScalar_word _ _ _ ha.neg (step_smooth hR none)]
  simp only [neg_smul]
  abel

theorem projectedValue_word (e : Eigen) (d : Data) (S : Point → Q) (x : Point)
    (hS : ContDiffAt ℝ ∞ S x) (he : e.Regular (d.U,d.K)) (hu : d.U ∈ Ω)
    (hbase : S x = pack d)
    (hF : ContDiffAt ℝ ∞ (valueProjection e d.V) (S x))
    (α : Word) (hα : α ≠ []) :
    jet α (valueProjection e d.V ∘ S) x =
      (e.frame d).polarizedValueDerivative (unpackValue (jet α S x)) +
        nonlinear α (valueProjection e d.V) S x := by
  rw [chain hS hF hα]
  congr 1
  have hv := (value_rhs_arbitrary_fixed_projection e d (unpackValue (jet α S x)) he hu).value
  rw [pack_unpackValue] at hv
  simpa only [PressureRows.D,hbase] using hv


open PressureRows (Chart D dy Axis clockChange)
open Divergence (dt)

theorem actual_clockMixed_word (q : Chart) (t : Point →L[ℝ] ℝ) (g : Point → ℝ)
    (x : Point) (i : Axis) (ht : t dt = 1) (hi : t (dy i) = 0)
    (α : Word) (hα : none ∈ α)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ContDiffAt ℝ ∞ (fun z => t z * D (dy i) g z) x)
    (h0 : ∀ᶠ z in 𝓝 x, D dt g z = 0)
    (hc : ∀ᶠ z in 𝓝 x, ContinuousAt (clockChange t dt g) z)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (clockChange t dt g z))
    (hP : ContDiffAt ℝ ∞ (nativeValue q ∘ clockChange t dt g) x)
    (hW : ContDiffAt ℝ ∞ (nativeSide q i ∘ clockChange t dt g) x)
    (hR : ContDiffAt ℝ ∞ (nativeRhs q ∘ clockChange t dt g) x) :
    let R := nativeRhs q ∘ clockChange t dt g
    let W := nativeSide q i ∘ clockChange t dt g
    let a := fun z => t z * D (dy i) g z
    let β := α.erase none
    jet α W x = g x • jet β (step (sideIndex i) R) x - a x • jet α R x +
      (lowerClock g β (step (sideIndex i) R) x +
        lowerClock (fun z => -a z) β (step none R) x) := by
  apply clockMixed_word _ _ _ _ _ α hα hg ha hR hW
  have nearby₂ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : Point → F} (hf : ContDiffAt ℝ ∞ f x) :
      ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 f z :=
    (hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from
      WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eventually (by simp)
  filter_upwards [hc,hv,eventually_eventually_nhds.mpr h0,
    nearby₂ hg,nearby₂ hP,nearby₂ hW,nearby₂ hR] with z hcz hvz h0z hgz hPz hWz hRz
  exact actual_clock_mixed q t g z i ht hi hcz hvz
    hgz h0z hPz (hWz.differentiableAt (by decide)) (hRz.differentiableAt (by decide))
end MHDFourCusp.MHD.PressureWord
