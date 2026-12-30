import MHDFourCusp.ClockVariation
import MHDFourCusp.ClockVariationCell
import MHDFourCusp.PressureGain

/-!
# Compression and the minimum over a full transverse cell

We fix a pressure radius common to the four families, then take ε
small. Every longitudinal minimizer lies strictly inside the cell.
The minimum over the cell has the same leading coefficient and error
as each longitudinal minimum. Only a right derivative is asserted
for the minimum over both periods.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem Localized SmallData)
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (level μ dJ)
open scoped ContDiff

variable {ε ρ δ L K A B s : ℝ} {i : Family} {τ : Family → ℝ}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {f : PressureRows.Chart} {b : Box}

/-- A relative error of 1/50 on each side gives a ratio at most 21/20. -/
def fraction (i : Family) := 49*i.k/50

theorem fraction_pos (i : Family) : 0 < fraction i := by
  unfold fraction
  have := i.k_pos
  positivity

def cap (i : Family) (L ρ : ℝ) := i.k + Leading.shift i L ρ

structure Conditions (ε ρ δ L K : ℝ) (i : Family) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  time : ε^50 < 1/4
  size : 0 < δ
  width : δ ≤ ρ/4
  cost : 0 < L
  close : Leading.shift i L ρ * ε^52 < (timingData i).curvature/2 * δ^2
  band : upper i * (ε^51 + δ^2) ≤ 1
  relative : K * ε ≤ i.k/50

theorem choose_radius (hρ : 0 < ρ) (hL : 0 < L) (K : Family → ℝ) :
    ∃ δ > (0:ℝ), δ ≤ ρ/4 ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, Conditions ε ρ δ L (K i) i := by
  have hh : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i, upper i * δ^2 < 1 :=
    eventually_all.mpr fun i => (continuousAt_const.mul
      (continuousAt_id.pow 2)).eventually_lt continuousAt_const (by norm_num)
  obtain ⟨δ,hd,hb⟩ := ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (show 0 < ρ/4 by positivity))).and
    (eventually_nhdsWithin_of_eventually_nhds hh)).exists
  refine ⟨δ,hd.1,hd.2,eventually_all.mpr fun i => ?_⟩
  have ha : ∀ᶠ ε in 𝓝 (0:ℝ), ε^50 < 1/4 :=
    (continuousAt_id.pow 50).eventually_lt continuousAt_const (by norm_num)
  have hm : ∀ᶠ ε in 𝓝 (0:ℝ), Leading.shift i L ρ * ε^52 <
      (timingData i).curvature/2 * δ^2 :=
    (continuousAt_const.mul (continuousAt_id.pow 52)).eventually_lt continuousAt_const
      (by simpa using mul_pos (half_pos (timingData i).curvature_pos) (pow_pos hd.1 2))
  have hu : ∀ᶠ ε in 𝓝 (0:ℝ), upper i * (ε^51 + δ^2) < 1 :=
    (continuousAt_const.mul ((continuousAt_id.pow 51).add continuousAt_const)).eventually_lt
      continuousAt_const (by simpa using hb i)
  have hv : ∀ᶠ ε in 𝓝 (0:ℝ), K i * ε < i.k/50 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using div_pos i.k_pos (show (0:ℝ) < 50 by norm_num))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    eventually_nhdsWithin_of_eventually_nhds (ha.and (hm.and (hu.and hv)))] with ε he h
  exact ⟨he.1,he.2,h.1,hd.1,hd.2,hL,h.2.1,h.2.2.1.le,h.2.2.2.le⟩

theorem space_event (s : ℝ) (z : PressureEnergy.Space) :
    PressureEnergy.event s z = event s (z 0) (fun j => z j.succ) := by
  funext j
  cases j with
  | none => simp [PressureEnergy.event,PressureEnergy.vec,event,liftY,Cartesian.e]
  | some j =>
    cases j using Fin.cases with
    | zero => simp [PressureEnergy.event,PressureEnergy.vec,event,liftY,Cartesian.e]
    | succ j => simp [PressureEnergy.event,PressureEnergy.vec,event,liftY,Cartesian.e]

theorem Fits.labels {T : ℝ} (h : Fits ε T δ b) {z : PressureEnergy.Space}
    (hz : z ∈ Icc b.lo b.hi) : |z 0| ≤ δ := by
  rw [h.left,h.right] at hz
  exact (CartesianEnergy.mem_cell.mp hz).1

theorem Fits.times (h : Fits ε (τ i) δ b) (hc : Conditions ε ρ δ L K i)
    (hs : s ∈ Icc b.start b.stop) :
    s ∈ interior (Times ε τ i) ∧ 0 < τ i-s ∧ τ i-s ≤ ε^50 := by
  rw [Times,interior_Icc]
  have he := h.start
  have hu := hs.2.trans_lt h.stop
  exact ⟨⟨by linarith only [he,hs.1,hc.time],hu⟩,
    by linarith only [hu,pow_pos hc.pos 50],by linarith only [he,hs.1]⟩

theorem Conditions.rho (hc : Conditions ε ρ δ L K i) : 0 < ρ := by
  linarith only [hc.size,hc.width]

theorem Conditions.rate_bounds (hc : Conditions ε ρ δ L K i) {v : ℝ}
    (hv : Signed ε K i v) :
    fraction i * ε ≤ -v ∧ -v ≤ (1+1/20)*(fraction i*ε) := by
  have ha := abs_le.mp hv.1
  have hm := mul_le_mul_of_nonneg_right hc.relative hc.pos.le
  unfold fraction
  constructor <;> linarith only [hm,ha.1,ha.2,mul_pos hc.pos i.k_pos]

structure TubeBounds (ε ρ L K : ℝ) (i : Family) (τ : Family → ℝ)
    (b : Box) (f : PressureRows.Chart) : Prop where
  upper : b.On (fun x => f.J x ≤ 1)
  falls : b.On (fun x => fraction i * ε ≤ -dJ f x .t)
  narrow : b.On (fun x => -dJ f x .t ≤ (1+1/20)*(fraction i * ε))
  clock : Time.Clock (μ b f) b.start b.stop (fraction i * ε)
  minimum : ∀ s ∈ Icc b.start b.stop,
    |μ b f s - ε*i.k*(τ i-s)| ≤ Leading.shift i L ρ * ε^2*(τ i-s)
  derivative : ∀ s ∈ Ico b.start b.stop, ∃ v, HasDerivWithinAt (μ b f) v (Ici s) s ∧
    Signed ε K i v
  entrance : |μ b f b.start - i.k*ε^51| ≤ Leading.shift i L ρ * ε^52
  scale : ShortStrip.Scale (μ b f) b.start (fraction i * ε) (cap i L ρ) (fraction i) ε

variable (hc : Conditions ε ρ δ L K i)
  (hf : Fits ε (τ i) δ b) (h : StrongCompression i τ ρ L A B u f)
  (hr : Rates ε ρ K τ i f)
include hc hf h

theorem pointwise (s : ℝ) (hs : s ∈ Icc b.start b.stop) (z : PressureEnergy.Space)
    (hz : z ∈ Icc b.lo b.hi) :
    let x := PressureEnergy.event s z
    ContDiffAt ℝ 1 f.J x ∧ 0 < f.J x ∧ f.J x ≤ 1 := by
  obtain ⟨ht,hp,hu⟩ := hf.times hc hs
  have hl := hf.labels hz
  have hd := inner_label hc.rho (abs_le.mp (hl.trans hc.width))
  dsimp only
  rw [space_event]
  obtain ⟨_,_,hs',h₁,h₂,_⟩ := h.labels s ht (fun j => z j.succ) _ hd
  refine ⟨(Reading.smooth_D hs').of_le (by decide),
    (mul_pos (lower_pos i) (add_pos_of_pos_of_nonneg (mul_pos hc.pos hp)
      (sq_nonneg _))).trans_le h₁, h₂.trans (le_trans ?_ hc.band)⟩
  apply mul_le_mul_of_nonneg_left _ (upper_pos i).le
  refine add_le_add ?_ (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hl 2)
  exact (mul_le_mul_of_nonneg_left hu hc.pos.le).trans_eq (by ring)

theorem restricted_minimum (hs : s ∈ Icc b.start b.stop) :
    |μ b f s - ε*i.k*(τ i-s)| ≤ Leading.shift i L ρ * ε^2*(τ i-s) := by
  have hm := cell_minimum (b := b) (f := f)
    (fun t ht z hz => (pointwise hc hf h t ht z hz).1) hs
  obtain ⟨ht,_,hu⟩ := hf.times hc hs
  apply abs_le.mpr
  constructor
  · obtain ⟨z,hz⟩ := hm.1
    let y : Y 2 := fun j => z.val j.succ
    have hl := (hf.labels z.property).trans hc.width
    have hmin : minimumCurve f ρ y s ≤ level b f s z := by
      rw [minimumCurve,compression,Function.comp_apply,center_event,level,space_event]
      exact (h.maximum s ht y).1.2 _ (abs_le.mp hl)
    linarith only [(abs_le.mp (h.value ht y)).1,hmin,hz]
  let m := ridge f ρ (event s 0 0)
  have h₁ : (timingData i).curvature/2 * m^2 ≤ Leading.shift i L ρ * ε^2*(τ i-s) :=
    (h.maximum s ht 0).2.2.2.2.2.2.1
  have h₂ := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (Leading.shift_pos i hc.cost ρ).le (sq_nonneg ε))
  have hl : |m| ≤ δ := by
    apply le_of_sq_le_sq _ hc.size.le
    rw [sq_abs]
    apply le_of_mul_le_mul_left _ (half_pos (timingData i).curvature_pos)
    linarith only [h₁,h₂,hc.close]
  let z : PressureEnergy.Space := Fin.cases m (fun _ => 0)
  have hz : z ∈ Icc b.lo b.hi := by
    rw [hf.left,hf.right]
    refine CartesianEnergy.mem_cell.mpr ⟨by simpa [z] using hl,fun j => ?_⟩
    simp [z,Real.pi_pos.le]
  have hmin : μ b f s ≤ minimumCurve f ρ 0 s := by
    refine (hm.2 ⟨⟨z,hz⟩,rfl⟩).trans_eq ?_
    rw [minimumCurve,compression,Function.comp_apply,center_event,level,space_event]
    simp [z,m]
    rfl
  linarith only [(abs_le.mp (h.value ht 0)).2,hmin]

include hr

theorem signed_on : b.On (fun x => Signed ε K i (dJ f x .t)) := by
  intro s hs z hz
  have hd := (pointwise hc hf h s hs z hz).1.differentiableAt le_rfl
  rw [dJ,PressureEnergy.partial_eq hd,space_event]
  exact hr.labels s (hf.times hc hs).1 _ _
    (inner_label hc.rho (abs_le.mp ((hf.labels hz).trans hc.width)))

theorem tube_bounds : TubeBounds ε ρ L K i τ b f := by
  have h₁ : b.On (ContDiffAt ℝ 1 f.J) := fun s hs z hz => (pointwise hc hf h s hs z hz).1
  have h₂ : b.On (fun x => 0 < f.J x) := fun s hs z hz => (pointwise hc hf h s hs z hz).2.1
  have h₃ : b.On (fun x => f.J x ≤ 1) := fun s hs z hz => (pointwise hc hf h s hs z hz).2.2
  have h₄ := signed_on hc hf h hr
  have h₅ : b.On (fun x => fraction i * ε ≤ -dJ f x .t) :=
    fun s hs z hz => (hc.rate_bounds (h₄ s hs z hz)).1
  obtain ⟨hw,hd⟩ := cell_clock h₁ (mul_pos (fraction_pos i) hc.pos) h₃ h₂ h₅
  have h₆ := restricted_minimum hc hf h (left_mem_Icc.mpr b.time)
  rw [hf.start,sub_sub_cancel] at h₆
  have h₇ : |μ b f b.start - i.k*ε^51| ≤ Leading.shift i L ρ * ε^52 := by
    rw [hf.start]
    simpa only [show ε*i.k*ε^50 = i.k*ε^51 by ring,
      show Leading.shift i L ρ * ε^2 * ε^50 = Leading.shift i L ρ * ε^52 by ring] using h₆
  refine ⟨h₃,h₅,fun s hs z hz => (hc.rate_bounds (h₄ s hs z hz)).2,hw,
    fun _ => restricted_minimum hc hf h,?_,h₇,hc.pos,
    (add_pos i.k_pos (Leading.shift_pos i hc.cost ρ)).le,fraction_pos i,?_,le_rfl⟩
  · intro s hs
    obtain ⟨z,_,hv⟩ := hd s hs
    exact ⟨_,hv,h₄ s (Ico_subset_Icc_self hs) z z.property⟩
  unfold cap
  linarith only [(abs_le.mp h₇).2,mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hc.pos.le hc.small (by decide : 51 ≤ 52))
    (Leading.shift_pos i hc.cost ρ).le]

end MHDFourCusp.Terminal.ClockVariation
end
