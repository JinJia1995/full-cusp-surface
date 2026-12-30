import MHDFourCusp.NativeStep
import MHDFourCusp.DifferenceTrace
import FullCuspShear
import SmoothLift

/-!
# The symmetric system at a longitudinal graph

For the graph t = R(x), use the local time τ = t - R(x). The additional
scalar h has initial value R'(x) and satisfies ∂τ h = 0. The physical
time matrix is I - h A₀. The symmetrizer of the normalized equation is
the original metric composed with this time matrix.

The auxiliary system in FullCuspShear forms its time matrix from the list
of transverse symbols. To let that list contain A₀, supply all three
spatial symbols. In the evolution equation keep the longitudinal block and
the two transverse blocks indexed by 1 and 2.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphStep
open Cusp FullShear PressureEnergy Set
open Divergence (Field dt dx spatial)
open scoped ContDiff

abbrev Aux := Aug.State State ℝ
abbrev Extended := Point → Aux

def tilt : ℝ →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 1)

def normal := Aug.clock symbol tilt
def domain := Aug.domain symbol metric Ω 0 tilt
def form := Aug.metric symbol metric tilt
def op := Aug.longitudinal longitudinal symbol 0 tilt 0
def trans (i : Fin 2) := Aug.transverse symbol 0 tilt i.succ

private theorem symbols : Branch.Symmetric longitudinal symbol metric Ω where
  domain := domain_open
  metric := MHD.symmetric.metric
  positive := MHD.symmetric.positive
  symmetry := MHD.symmetric.symmetry
  longitudinal := MHD.symmetric.longitudinal
  transverse i _ hu := symbol_smooth i hu
  adjA := MHD.symmetric.adjA
  adjD i _ hu := symbol_adj i hu

theorem symmetric : Branch.Symmetric op trans form domain := by
  have h := Aug.symmetric symbols 0 tilt 0 (by simp)
  exact ⟨h.domain,h.metric,h.positive,h.symmetry,h.longitudinal,
    fun i => h.transverse i.succ,h.adjA,fun i => h.adjD i.succ⟩

theorem normal_apply (w : Aux) (v : State) :
    normal w v = v - Aug.passive w • longitudinal (Aug.physical w) v := by
  rw [normal, Aug.clock, Aug.timeMatrix_apply, Fin.sum_univ_succ]
  simp [tilt, longitudinal]

/-- The longitudinal speed bound suffices for a graph independent of y. -/
def Safe (K : Set State) : Prop :=
  ∀ u ∈ K, u ∈ Ω ∧ |u (v 0)| + ConeSpeed.speed u ≤ 7 / 4

theorem safe_ball : ∃ ρ : ℝ, 0 < ρ ∧ Safe (Metric.closedBall rest ρ) := by
  obtain ⟨ρ,hρ,hK,h⟩ := ConeSpeed.closed_ball_speed ConeSpeed.speed_margin
  exact ⟨ρ,hρ,fun u hu => ⟨(hK hu).1,(h u hu 0).le⟩⟩

variable {K G : Set State} {u : State} {h : ℝ} {w : Aux}

theorem normal_lower (safe : Safe K) (hu : u ∈ K) (hh : |h| ≤ 1/2) (x : State) :
    1/8 * metric u x x ≤ metric u (normal (Aug.pair u h) x) x := by
  obtain ⟨hp,hs⟩ := safe u hu
  have hz := ConeSpeed.metric_nonneg hp x
  have hc : |metric u (longitudinal u x) x| ≤ 7/4 * metric u x x :=
    (ConeSpeed.symbol_bound 0 hp x).trans (mul_le_mul_of_nonneg_right hs hz)
  have hb := mul_le_mul hh hc (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hb
  simp only [normal_apply,Aug.physical_pair,Aug.passive_pair,map_sub,map_smul,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  linarith only [(le_abs_self _).trans hb]

theorem pair_mem (safe : Safe K) (hu : u ∈ K) (hh : |h| ≤ 1/2) :
    Aug.pair u h ∈ domain := by
  have hp := (safe u hu).1
  exact ⟨hp,by simp [Aug.scale],fun x hx =>
    (mul_pos (by norm_num : (0:ℝ) < 1/8) (metric_pos hp x hx)).trans_le
      (normal_lower safe hu hh x)⟩

def box (K : Set State) : Set Aux := {w | Aug.physical w ∈ K ∧ |Aug.passive w| ≤ 1/2}
def tube (G : Set State) : Set Aux := domain ∩ Aug.physical ⁻¹' G

theorem box_compact (hK : IsCompact K) : IsCompact (box K) := by
  have h := (hK.prod (isCompact_Icc (a := -(1/2 : ℝ)) (b := 1/2))).image
    (Aug.coords (E := State) (W := ℝ)).symm.continuous
  convert h using 1
  ext w
  constructor
  · intro hw
    exact ⟨(Aug.physical w, Aug.passive w),⟨hw.1,abs_le.mp hw.2⟩, Aug.state_ext rfl rfl⟩
  · rintro ⟨⟨u,x⟩,⟨hu,hx⟩,rfl⟩
    exact ⟨hu,abs_le.mpr hx⟩

theorem tube_open (hG : IsOpen G) : IsOpen (tube G) :=
  symmetric.domain.inter (hG.preimage Aug.physical.continuous)

theorem box_sub (safe : Safe K) (hK : K ⊆ G) : box K ⊆ tube G := by
  intro z hz
  have e : Aug.pair (Aug.physical z) (Aug.passive z) = z := Aug.state_ext rfl rfl
  exact ⟨e ▸ pair_mem safe hz.1 hz.2,hK hz.1⟩

/-- Separate the physical equation and the stationary scalar equation. -/
theorem row_iff (hw : w ∈ domain) (t : Aux) (q : Fin 3 → Aux) :
    t + op w (q 0) + (∑ i, trans i w (q i.succ)) = 0 ↔
      residual (Aug.physical w) (normal w (Aug.physical t))
        (fun j => Aug.physical (q j)) = 0 ∧ Aug.passive t = 0 := by
  have E := Aug.row_iff hw longitudinal 0 t 0 q
  simp only [map_zero,add_zero,Aug.scale,ContinuousLinearMap.zero_apply,
    one_smul,zero_add] at E
  rw [Fin.sum_univ_succ, ← add_assoc] at E
  exact E

def extract (F : Extended) : Field := Aug.physical ∘ F
def frozen (F : Extended) : Point → ℝ := Aug.passive ∘ F

theorem equation_iff {F : Extended} {z : Point}
    (hf : DifferentiableAt ℝ F z) (hz : F z ∈ domain) :
    Cartesian.equation op trans F z ↔
      residual (extract F z) (normal (F z) (fderiv ℝ (extract F) z dt))
        (spatial (extract F) z) = 0 ∧ fderiv ℝ (frozen F) z dt = 0 := by
  have hu := ((Aug.physical (E := State) (W := ℝ)).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have hh := ((Aug.passive (E := State) (W := ℝ)).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  unfold extract frozen spatial
  rw [hu,hh]
  exact row_iff hz _ (fun i => fderiv ℝ F z (dx i))

end MHDFourCusp.MHD.GraphStep
