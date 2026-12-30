import MHDFourCusp.TiltedJointEntryClock
import MHDFourCusp.TiltedJointHorizon
import MHDFourCusp.CollarCutLabel
import MHDFourCusp.LowerMatrixTrace
import MHDFourCusp.PressureTraceLine

/-!
# Entrance separation on the moving pressure collar

The derivative of the cutoff is supported on a fixed set of labels
in the tilted box. The initial spacing is evaluated in the physical
chart, *before* the lapse is inserted. Its quadratic label bound is
available from the pressure trace. Only the first time component of
the drift is used to propagate this separation.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event)
open PressureRows (D)
open Divergence (dt)
open MHDFourCusp.Terminal (lower lower_pos)
open MHDFourCusp.Terminal.ClockVariation (cutoff)
open MHDFourCusp.Terminal.EntranceCell (cutoff_collar_label PressureTrace)
open scoped ContDiff

/-- The cutoff of width Δ ε² is constant through half its radius. -/
def collarFloor (i : Family) (Δ : ℝ) := LowerMatrix.floor (lower i) (Δ/2)

theorem collarFloor_pos (i : Family) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < collarFloor i Δ :=
  LowerMatrix.floor_pos (lower_pos i) (half_pos hΔ)

private theorem quadratic_collar {a Δ ε ρ x J : ℝ} (ha : 0 < a) (hΔ : 0 < Δ)
    (hw : Δ*ε^2 ≤ ρ) (hx : ρ/2 ≤ |x|) (hf : a*x^2 ≤ J) :
    2*(a*(Δ/2)^2/2)*ε^4 ≤ J := by
  have hl : Δ*ε^2/2 ≤ |x| := (div_le_div_of_nonneg_right hw (by norm_num)).trans hx
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [sq_abs] at hs
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hs ha.le).trans hf)

private theorem cone_from_rates {X : Type*} [TopologicalSpace X]
    {J V : ℝ → X → ℝ} {m : ℝ → ℝ} {a b ε K : ℝ} {i : Family}
    (slab : Spacing.Slab J V m a b)
    (hsmall : K*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hin : ∀ z, |V a z + ε*i.k| ≤ K*ε^2)
    (hdrift : ∀ s ∈ Ico a b, ∀ z, |V s z - V a z| ≤ ε^5)
    (t : ℝ) (ht : t ∈ Icc a b) (z : X) :
    clockFactor i*ε*(t-a) ≤ J a z - J t z ∧
      J a z - J t z ≤ fastFactor i*ε*(t-a) := by
  have cont (y : X) : Continuous (fun s => J s y) :=
    slab.joint.comp (continuous_id.prodMk continuous_const)
  have rates (s) (hs : s ∈ Ico a t) (y : X) :
      HasDerivAt (fun u => J u y) (V s y) s ∧
        -(fastFactor i*ε) ≤ V s y ∧ V s y ≤ -(clockFactor i*ε) := by
    have hu : s ∈ Ico a b := ⟨hs.1,hs.2.trans_le ht.2⟩
    obtain ⟨h₀,h₁⟩ := abs_le.mp (hin y)
    obtain ⟨h₂,h₃⟩ := abs_le.mp (hdrift s hu y)
    refine ⟨slab.deriv s hu y,?_⟩
    unfold fastFactor clockFactor
    constructor <;> linarith only [h₀,h₁,h₂,h₃,hsmall]
  exact (spacing_cone (m := m) (D := V) (c := clockFactor i*ε) (d := fastFactor i*ε)
    (fun y => (cont y).continuousOn) rates (fun s hs =>
      slab.least s (Icc_subset_Icc_right ht.2 hs)) (left_mem_Icc.mpr ht.1)).1 z

variable {k : Cut} {b B : Box} {i : Family} {ψ : Point → ℝ}
  {δ ε K G Δ ρ η : ℝ}

namespace EntryData
variable (h : k.EntryData b B i ψ δ ε K G)
include h

/-- Both the missing mass region and the signed face region use the
same entrance estimate. `hf` is supplied e.g. by `PressureTrace.floor`
or by `Terminal.EntranceCell.label_face`. -/
theorem initial_collar (he : 0 < ε) (hΔ : 0 < Δ) (hw : Δ*ε^2 ≤ ρ)
    (hχ : b.χ = cutoff ρ) (hf : LowerMatrix.Face B k.q (lower i)) :
    ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 ∨ b.slope z ≠ 0 →
      2*collarFloor i Δ*ε^4 ≤ k.q.J (event B.start z) := by
  intro z hz hn
  have hr := (mul_pos hΔ (pow_pos he 2)).trans_le hw
  exact quadratic_collar (lower_pos i) hΔ hw (cutoff_collar_label hr hχ hn) (hf z (h.cell ▸ hz))

/-- The slope control applies even at labels which never attain the
spatial minimum. In particular it is valid on both transition layers. -/
theorem spacing_drop (he : 0 < ε) (he₁ : ε ≤ 1)
    (hsmall : ((1+G)*K + G*i.k)*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hd : b.On (fun x => k.FirstDrift x ε))
    (s : ℝ) (hs : s ∈ Icc b.start b.stop) (z : Cell b) :
    clockFactor i*ε*(s-b.start) ≤ k.q.J (event B.start z) - k.q.J (k.F (event s z)) ∧
    k.q.J (event B.start z) - k.q.J (k.F (event s z)) ≤ fastFactor i*ε*(s-b.start) := by
  obtain ⟨J,V,slab,eq,_,_,hr⟩ := h.spacing_slab he he₁
  have ha := left_mem_Icc.mpr b.time
  have packed (t) (ht : t ∈ Icc b.start b.stop) (y : Cell b) :
      ContDiffAt ℝ ∞ (state k.q ∘ k.F) (event t y) :=
    (material_packed_near (profile_smooth h.lapse h.profile) (h.chart t ht y y.property)).self_of_nhds
  have drift (t) (ht : t ∈ Ico b.start b.stop) (y : Cell b) :
      |V t y - V b.start y| ≤ ε^5 := by
    have hu := Ico_subset_Icc_self ht
    have hjet := hd t hu y y.property [none] (by decide)
    rw [entry_event (s := t) h.time (h.zero y)] at hjet
    have heq (u) (hv : u ∈ Icc b.start b.stop) :
        V u y = TerminalTrace.spacingMap (jet [none] (state k.q ∘ k.F) (event u y)) :=
      (eq u hv y).2.trans (jet_linear (packed u hv y) TerminalTrace.spacingMap [none])
    rw [heq t hu,heq _ ha,← map_sub,← Real.norm_eq_abs]
    let w := jet [none] (state k.q ∘ k.F) (event t y) -
      jet [none] (state k.q ∘ k.F) (event b.start y)
    exact ((norm_fst_le w.2.1).trans ((norm_fst_le w.2).trans (norm_snd_le w))).trans hjet
  have hc := cone_from_rates slab hsmall hr drift s hs z
  rw [(eq _ ha z).1,(eq s hs z).1,h.entry_point z] at hc
  exact hc

theorem spacing_upper (he : 0 < ε) (he₁ : ε ≤ 1)
    (hsmall : ((1+G)*K + G*i.k)*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hd : b.On (fun x => k.FirstDrift x ε)) :
    b.On (fun x => k.q.J (k.F x) ≤ 1) := by
  intro s hs z hz
  have hl := (h.spacing_drop he he₁ hsmall hd s hs ⟨z,hz⟩).1
  have h₀ := mul_nonneg (mul_pos (clockFactor_pos i) he).le (sub_nonneg.mpr hs.1)
  exact (sub_nonneg.mp (h₀.trans hl)).trans (h.face.upper z (h.cell ▸ hz))

theorem collar_label (he : 0 < ε) (he₁ : ε ≤ 1)
    (hsmall : ((1+G)*K + G*i.k)*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hmargin : fastFactor i * (((51/50)*i.k)/clockFactor i) * ε^46 ≤ η)
    (hd : b.On (fun x => k.FirstDrift x ε))
    (s : ℝ) (hs : s ∈ Icc b.start b.stop) (z : Cell b)
    (hf : 2*η*ε^4 ≤ k.q.J (event B.start z)) :
    η*ε^4 ≤ k.q.J (k.F (event s z)) := by
  have hc := (h.entry_clock he he₁ hsmall hd).1
  have ht := clock_duration hc (clockFactor_pos i) he (h.initial_cap he he₁) hs
  exact collar_survives he hmargin ht hf (h.spacing_drop he he₁ hsmall hd s hs z).2

/-- Supply the lower spacing hypothesis of `faces_prefix` from the
physical entrance face alone. -/
theorem collar_spacing (he : 0 < ε) (he₁ : ε ≤ 1)
    (hsmall : ((1+G)*K + G*i.k)*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hmargin : fastFactor i * (((51/50)*i.k)/clockFactor i) * ε^46 ≤ η)
    (hd : b.On (fun x => k.FirstDrift x ε))
    (hface : ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 → 2*η*ε^4 ≤ k.q.J (event B.start z)) :
    ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 →
      η*ε^4 ≤ k.q.J (k.F (event s z)) :=
  fun s hs z hz hn => h.collar_label he he₁ hsmall hmargin hd s hs ⟨z,hz⟩ (hface z hz hn)

/-- With the standard cutoff, a physical incoming pressure trace
already contains the needed geometric inequality. The cutoff may be
wider than Δ ε²; no derivative of it enters the constant. -/
theorem trace_collar {R A : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1)
    (hsmall : ((1+G)*K + G*i.k)*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hmargin : fastFactor i * (((51/50)*i.k)/clockFactor i) * ε^46 ≤ collarFloor i Δ)
    (hd : b.On (fun x => k.FirstDrift x ε)) (hΔ : 0 < Δ) (hw : Δ*ε^2 ≤ ρ)
    (hχ : b.χ = cutoff ρ) (hf : PressureTrace i B k.q ε R A) :
    ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 ∨ b.slope z ≠ 0 →
      collarFloor i Δ*ε^4 ≤ k.q.J (k.F (event s z)) :=
  fun s hs z hz hn => h.collar_label he he₁ hsmall hmargin hd s hs ⟨z,hz⟩
    (h.initial_collar he hΔ hw hχ hf.floor z hz hn)

end EntryData

/-- Common margins before the choice of the cut or the prefix. -/
theorem four_entry_collar_margins (K G Δ : Family → ℝ) (hΔ : ∀ i, 0 < Δ i) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ r → ∀ i : Family,
      ((1+G i)*K i + G i*i.k)*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε ∧
      fastFactor i * (((51/50)*i.k)/clockFactor i) * ε^46 ≤ collarFloor i (Δ i) := by
  obtain ⟨r,hr,hr₁,hs⟩ := four_clock_margin (fun i => (1+G i)*K i + G i*i.k)
  obtain ⟨d,hd,_,hc⟩ := four_collar_margin (fun i => (51/50)*i.k)
    (fun i => collarFloor i (Δ i)) (fun i => collarFloor_pos i (hΔ i))
  exact ⟨min r d,lt_min hr hd,(min_le_left _ _).trans hr₁,fun ε he hε i =>
    ⟨hs ε he ((le_min_iff.mp hε).1) i,hc ε he ((le_min_iff.mp hε).2) i⟩⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
