import MHDFourCusp.Divergence
import FullCuspShear

/-! The normal system at a graph depending on all three Cartesian
variables. The three components of the graph gradient are stationary
auxiliary unknowns. -/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullShear Set
open Divergence (Point Field dt dx spatial)
open scoped ContDiff

abbrev Slope := Fin 3 → ℝ
abbrev SlopeState := PiLp 2 (fun _ : Fin 3 => ℝ)
abbrev Aux := Aug.State State SlopeState
abbrev Extended := Point → Aux

def slopeEquiv : SlopeState ≃L[ℝ] Slope :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

def tilt : SlopeState →L[ℝ] Slope := slopeEquiv.toContinuousLinearMap

def embedSlope : Slope →L[ℝ] SlopeState := slopeEquiv.symm.toContinuousLinearMap

@[simp] theorem tilt_embed (h : Slope) : tilt (embedSlope h) = h :=
  slopeEquiv.apply_symm_apply h

@[simp] theorem embed_tilt (h : SlopeState) : embedSlope (tilt h) = h :=
  slopeEquiv.symm_apply_apply h

def normal := Aug.clock symbol tilt
def domain : Set Aux := Aug.domain symbol metric Ω (0 : SlopeState →L[ℝ] ℝ) tilt
def form := Aug.metric symbol metric tilt
def op : Aux → Aux →L[ℝ] Aux := Aug.longitudinal longitudinal symbol 0 tilt 0
def trans (i : Fin 2) : Aux → Aux →L[ℝ] Aux := Aug.transverse symbol 0 tilt i.succ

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

theorem normal_apply (w : Aux) (x : State) :
    normal w x = x - ∑ j, (tilt (Aug.passive w) j) • symbol j (Aug.physical w) x := by
  simp only [normal,Aug.clock,Aug.timeMatrix_apply]

def slopeSize (h : Slope) : ℝ := ∑ j, |h j|

/-- Only the quadratic-form bound is needed to straighten the system.
The actual MHD speed estimate supplies it in the physical restart. -/
def Safe (K : Set State) : Prop :=
  ∀ u ∈ K, u ∈ Ω ∧ ∀ (j : Fin 3) (x : State),
    |metric u (symbol j u x) x| ≤ 7/4 * metric u x x

variable {K G : Set State} {u : State} {h : Slope} {w : Aux}

theorem normal_lower (safe : Safe K) (hu : u ∈ K) (hh : slopeSize h ≤ 9/16) (x : State) :
    1/64 * metric u x x ≤ metric u (normal (Aug.pair u (embedSlope h)) x) x := by
  obtain ⟨hp,hs⟩ := safe u hu
  have hz : 0 ≤ metric u x x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (metric_pos hp x hx).le
  have hi (j : Fin 3) : h j * metric u (symbol j u x) x ≤ |h j| * (7/4 * metric u x x) := by
    calc
      _ ≤ |h j * metric u (symbol j u x) x| := le_abs_self _
      _ = |h j| * |metric u (symbol j u x) x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs j x) (abs_nonneg _)
  have hf := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hi j)
  rw [← Finset.sum_mul] at hf
  have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ 7/4 * metric u x x by positivity)
  change (∑ j, h j * metric u (symbol j u x) x) ≤ slopeSize h * (7/4 * metric u x x) at hf
  simp only [normal_apply,Aug.physical_pair,Aug.passive_pair,tilt_embed,map_sub,map_sum,map_smul,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  linarith only [hf,hh']

theorem pair_mem (safe : Safe K) (hu : u ∈ K) (hh : slopeSize h ≤ 9/16) :
    Aug.pair u (embedSlope h) ∈ domain := by
  have hp := (safe u hu).1
  exact ⟨hp,by simp [Aug.scale],fun x hx =>
    (mul_pos (by norm_num : (0:ℝ) < 1/64) (metric_pos hp x hx)).trans_le
      (normal_lower safe hu hh x)⟩

def box (K : Set State) : Set Aux :=
  {w | Aug.physical w ∈ K ∧ slopeSize (tilt (Aug.passive w)) ≤ 9/16}
def tube (G : Set State) : Set Aux := domain ∩ Aug.physical ⁻¹' G

theorem box_compact (hK : IsCompact K) : IsCompact (box K) := by
  let S := {h : Slope | slopeSize h ≤ 9/16}
  have hs : Continuous slopeSize :=
    continuous_finset_sum _ (fun j _ => (continuous_apply j).abs)
  have hS : IsCompact S := by
    have hc := isCompact_closedBall (0 : Slope) (9/16)
    have hclosed : IsClosed S := isClosed_le hs continuous_const
    apply hc.of_isClosed_subset hclosed
    intro k hk
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 9/16)]
    intro j
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun i : Fin 3 => |k i|)
      (fun i _ => abs_nonneg (k i)) (Finset.mem_univ j)).trans hk
  have hc := (hK.prod (hS.image embedSlope.continuous)).image
    (Aug.coords (E := State) (W := SlopeState)).symm.continuous
  convert hc using 1
  ext w
  constructor
  · intro hw
    refine ⟨(Aug.physical w,Aug.passive w),⟨hw.1,?_⟩,Aug.state_ext rfl rfl⟩
    exact ⟨tilt (Aug.passive w),hw.2,embed_tilt _⟩
  · rintro ⟨⟨u,k⟩,⟨hu,⟨j,hj,rfl⟩⟩,rfl⟩
    exact ⟨hu,by simpa only [Aug.passive_pair,tilt_embed] using hj⟩

theorem tube_open (hG : IsOpen G) : IsOpen (tube G) :=
  symmetric.domain.inter (hG.preimage Aug.physical.continuous)

theorem box_sub (safe : Safe K) (hK : K ⊆ G) : box K ⊆ tube G := by
  intro z hz
  have e : Aug.pair (Aug.physical z) (embedSlope (tilt (Aug.passive z))) = z := by
    rw [embed_tilt]; exact Aug.state_ext rfl rfl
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
def frozen (F : Extended) : Point → SlopeState := Aug.passive ∘ F

theorem equation_iff {F : Extended} {z : Point}
    (hf : DifferentiableAt ℝ F z) (hz : F z ∈ domain) :
    Cartesian.equation op trans F z ↔
      residual (extract F z) (normal (F z) (fderiv ℝ (extract F) z dt))
        (spatial (extract F) z) = 0 ∧ fderiv ℝ (frozen F) z dt = 0 := by
  have hu := ((Aug.physical (E := State) (W := SlopeState)).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have hh := ((Aug.passive (E := State) (W := SlopeState)).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  unfold extract frozen spatial
  rw [hu,hh]
  exact row_iff hz _ (fun i => fderiv ℝ F z (dx i))

end MHDFourCusp.MHD.GraphVector

#print axioms MHDFourCusp.MHD.GraphVector.symmetric
#print axioms MHDFourCusp.MHD.GraphVector.equation_iff
