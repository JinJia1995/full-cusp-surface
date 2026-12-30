import MHDFourCusp.PressureMultiplier
import CellIntegration

/-!
# Conservation laws on a finite pressure cell

We work on a closed time interval, a finite label interval and a
rectangular pair of periods. Integrals use ordinary Lebesgue measure
on the period cell. The spatial cutoff vanishes at the two label
endpoints. No flux condition is imposed on an interior label.

The upstream cell integration theorem cancels the flux on opposite
transverse faces. The correction from differentiating χ² keeps its
sign. The final time integration uses only the right derivative.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy
open Cusp MeasureTheory Set
open scoped ContDiff

abbrev Space := Strip.Point 2
abbrev Flux := Dir → Point → ℝ

def event (t : ℝ) (z : Space) : Point := t • vec .t + Cartesian.spatial 2 z

def diagonal (F : Flux) (j : Dir) (x : Point) := fderiv ℝ (F j) x (vec j)

def spaceDiv (F : Flux) (x : Point) :=
  diagonal F .a x + ∑ i, diagonal F (.y i) x

def totalDiv (F : Flux) (x : Point) := diagonal F .t x + spaceDiv F x

structure Box where
  start : ℝ
  stop : ℝ
  lo : Space
  hi : Space
  χ : ℝ → ℝ
  time : start ≤ stop
  sides : lo ≤ hi
  period : ∀ i : Fin 2, lo i.succ < hi i.succ
  smooth : ContDiff ℝ 1 χ
  left : χ (lo 0) = 0
  right : χ (hi 0) = 0

namespace Box

variable (b : Box)

def shift (i : Fin 2) := (b.hi i.succ - b.lo i.succ) • vec (.y i)
def weight (z : Space) := b.χ (z 0) ^ 2
def slope (z : Space) := 2 * b.χ (z 0) * deriv b.χ (z 0)

def On (P : Point → Prop) :=
  ∀ t ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, P (event t z)

def slab := Icc b.start b.stop ×ˢ Icc b.lo b.hi

def Joint (f : Point → ℝ) :=
  ContinuousOn (fun p : ℝ × Space => f (event p.1 p.2)) b.slab

def mass (f : Point → ℝ) (t : ℝ) :=
  ∫ z in Icc b.lo b.hi, b.weight z * f (event t z)

def collar (F : Flux) (t : ℝ) :=
  ∫ z in Icc b.lo b.hi, b.slope z * F .a (event t z)

def volume (f : Point → ℝ) := ∫ t in b.start..b.stop, b.mass f t
def edge (F : Flux) := ∫ t in b.start..b.stop, b.collar F t

structure RegularFlux (F : Flux) : Prop where
  smooth : b.On (fun x => ∀ j, ContDiffAt ℝ 1 (F j) x)
  periodic : ∀ i, Function.Periodic (F (.y i)) (b.shift i)

theorem shift_label (i : Fin 2) : b.shift i (some 0) = 0 := by
  simp [shift, vec, Cartesian.e, Pi.single_apply]

theorem weight_cont : Continuous b.weight :=
  (b.smooth.continuous.comp (continuous_apply 0)).pow 2

theorem slope_cont : Continuous b.slope :=
  (continuous_const.mul (b.smooth.continuous.comp (continuous_apply 0))).mul
    ((b.smooth.continuous_deriv le_rfl).comp (continuous_apply 0))

theorem event_cont : Continuous (fun p : ℝ × Space => event p.1 p.2) :=
  (continuous_fst.smul continuous_const).add
    ((Cartesian.spatial 2).continuous.comp continuous_snd)

variable {b} {F : Flux} {f g : Point → ℝ} {t : ℝ}

theorem Joint.of_at (h : b.On (fun x => ContinuousAt f x)) : b.Joint f :=
  fun p hp => ((h _ hp.1 _ hp.2).comp (x := p) event_cont.continuousAt).continuousWithinAt

theorem Joint.add (hf : b.Joint f) (hg : b.Joint g) : b.Joint (fun x => f x + g x) :=
  ContinuousOn.add hf hg

theorem Joint.sub (hf : b.Joint f) (hg : b.Joint g) : b.Joint (fun x => f x - g x) :=
  ContinuousOn.sub hf hg

theorem Joint.slice (hf : b.Joint f) (ht : t ∈ Icc b.start b.stop) :
    ContinuousOn (fun z => f (event t z)) (Icc b.lo b.hi) :=
  (show ContinuousOn (fun p : ℝ × Space => f (event p.1 p.2)) b.slab from hf).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨ht,hz⟩)

theorem Joint.integrable (hf : b.Joint f) (ht : t ∈ Icc b.start b.stop) :
    IntegrableOn (fun z => b.weight z * f (event t z)) (Icc b.lo b.hi) :=
  (b.weight_cont.continuousOn.mul (hf.slice ht)).integrableOn_Icc

theorem Joint.mass_cont (hf : b.Joint f) :
    ContinuousOn (b.mass f) (Icc b.start b.stop) := by
  let G := fun t z => b.weight z * f (event t z)
  have hc : ContinuousOn (fun p : ℝ × Space => G p.1 p.2) b.slab :=
    (b.weight_cont.comp continuous_snd).continuousOn.mul hf
  let H := fun t (z : Icc b.lo b.hi) => G (Cell.clip b.start b.stop t) z
  have hh := Spatial.continuous_integral (Cell.cellVolume b.lo b.hi) (f := H)
    (Cell.continuous_clip (f := G) b.time hc)
  apply hh.continuousOn.congr
  intro s hs
  simp only [H, Cell.clip_eq hs]
  exact (integral_subtype_comap measurableSet_Icc (G s)).symm

theorem Joint.time_integrable (hf : b.Joint f) :
    IntervalIntegrable (b.mass f) MeasureTheory.volume b.start b.stop :=
  (show ContinuousOn (b.mass f) (uIcc b.start b.stop) by
    rw [uIcc_of_le b.time]; exact hf.mass_cont).intervalIntegrable

theorem Joint.mass_add (hf : b.Joint f) (hg : b.Joint g) (ht : t ∈ Icc b.start b.stop) :
    b.mass (fun x => f x + g x) t = b.mass f t + b.mass g t := by
  simp only [mass, mul_add]
  exact integral_add (hf.integrable ht) (hg.integrable ht)

theorem Joint.volume_add (hf : b.Joint f) (hg : b.Joint g) :
    b.volume (fun x => f x + g x) = b.volume f + b.volume g := by
  unfold volume
  rw [← intervalIntegral.integral_add hf.time_integrable hg.time_integrable]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le b.time]
  exact fun _ ht => hf.mass_add hg ht

theorem Joint.mass_le (hf : b.Joint f) (hg : b.Joint g)
    (h : b.On (fun x => f x ≤ g x)) (ht : t ∈ Icc b.start b.stop) :
    b.mass f t ≤ b.mass g t := by
  apply setIntegral_mono_on (hf.integrable ht) (hg.integrable ht) measurableSet_Icc
  exact fun z hz => mul_le_mul_of_nonneg_left (h t ht z hz) (sq_nonneg _)

theorem Joint.volume_le (hf : b.Joint f) (hg : b.Joint g)
    (h : b.On (fun x => f x ≤ g x)) : b.volume f ≤ b.volume g :=
  intervalIntegral.integral_mono_on b.time hf.time_integrable hg.time_integrable
    (fun _ ht => hf.mass_le hg h ht)


namespace RegularFlux

theorem joint (h : b.RegularFlux F) (j : Dir) : b.Joint (F j) :=
  Joint.of_at fun t ht z hz => (h.smooth t ht z hz j).continuousAt

theorem diff_cont (h : b.RegularFlux F) (j : Dir) :
    b.On (fun x => ContinuousAt (diagonal F j) x) := by
  intro s hs z hz
  exact (((h.smooth s hs z hz j).fderiv_right (m := 0) (by simp)).clm_apply
    (contDiffAt_const (c := vec j))).continuousAt

theorem spatial (h : b.RegularFlux F) : b.Joint (spaceDiv F) := by
  apply Joint.of_at
  intro s hs z hz
  unfold spaceDiv
  simp only [Fin.sum_univ_two]
  exact (h.diff_cont .a s hs z hz).add
    ((h.diff_cont (.y 0) s hs z hz).add (h.diff_cont (.y 1) s hs z hz))

theorem time (h : b.RegularFlux F) : b.Joint (diagonal F .t) :=
  Joint.of_at (h.diff_cont .t)

theorem total (h : b.RegularFlux F) : b.Joint (totalDiv F) := h.time.add h.spatial

theorem collar_cont (h : b.RegularFlux F) :
    ContinuousOn (b.collar F) (Icc b.start b.stop) := by
  let G := fun t z => b.slope z * F .a (event t z)
  have hc : ContinuousOn (fun p : ℝ × Space => G p.1 p.2) b.slab :=
    (b.slope_cont.comp continuous_snd).continuousOn.mul (h.joint .a)
  let H := fun t (z : Icc b.lo b.hi) => G (Cell.clip b.start b.stop t) z
  have hh := Spatial.continuous_integral (Cell.cellVolume b.lo b.hi) (f := H)
    (Cell.continuous_clip (f := G) b.time hc)
  apply hh.continuousOn.congr
  intro s hs
  simp only [H, Cell.clip_eq hs]
  exact (integral_subtype_comap measurableSet_Icc (G s)).symm

theorem cell (h : b.RegularFlux F) :
    Cell.Regular b.start b.stop b.lo b.hi (fun t z => F .t (event t z))
      (fun t z => diagonal F .t (event t z)) := by
  refine ⟨h.joint .t, h.time, ?_⟩
  intro s hs z hz
  have he : HasDerivAt (fun t => event t z) (vec .t) s := by
    simpa only [one_smul] using
      ((hasDerivAt_id' s).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
  have hd := (h.smooth s (Ico_subset_Icc_self hs) z hz .t).differentiableAt le_rfl
  exact (hd.hasFDerivAt.comp_hasDerivAt s he).hasDerivWithinAt

/-- Both transverse integrals vanish. The remaining normal derivative
is moved onto χ², with the integration-by-parts sign. -/
theorem spatial_integral (h : b.RegularFlux F) (ht : t ∈ Icc b.start b.stop) :
    b.mass (spaceDiv F) t = -b.collar F t := by
  let X := fun t (z : Icc b.lo b.hi) => event t z
  have law := StripNorm.StripIntegration.of_cell
    (e := vec) (a := .a) (y := fun i : Fin 2 => .y i) (L := Cartesian.spatial 2)
    (χ' := deriv b.χ) b.sides b.left b.right
    (fun s _ => (b.smooth.differentiable le_rfl s).hasDerivAt)
    (b.smooth.continuous_deriv le_rfl).continuousOn (fun s => s • vec .t)
    Fin.succ Fin.succ_ne_zero (Cartesian.spatial_single (0 : Fin 3))
    (fun i => Cartesian.spatial_single i.succ) b.start b.stop
  have hc : Continuous (fun z : Icc b.lo b.hi => b.χ (z.val 0)) :=
    b.smooth.continuous.comp ((continuous_apply 0).comp continuous_subtype_val)
  have hd : Continuous (fun z : Icc b.lo b.hi => b.slope z) :=
    b.slope_cont.comp continuous_subtype_val
  have hx : Continuous (X t) :=
    continuous_const.add ((Cartesian.spatial 2).continuous.comp continuous_subtype_val)
  have hp (i : Fin 2) (z w : Icc b.lo b.hi)
      (he : StripNorm.cellPair b.lo b.hi i.succ z w) :
      F (.y i) (X t z) = F (.y i) (X t w) := by
    have hw : X t w = X t z + b.shift i := by
      unfold StripNorm.cellPair at he
      simp only [X, event, he, map_add, map_smul, Cartesian.spatial_single, shift, vec, add_assoc]
    rw [hw, h.periodic i]
  have hh := (law.integrate_flux hc hd ht hx F
    (fun j z => h.smooth _ ht _ z.property j) hp).2.2
  rw [mass, collar, ← integral_subtype_comap measurableSet_Icc,
    ← integral_subtype_comap measurableSet_Icc]
  exact hh

theorem rate (h : b.RegularFlux F) (ht : t ∈ Ico b.start b.stop) :
    HasDerivWithinAt (b.mass (F .t)) (b.mass (totalDiv F) t + b.collar F t) (Ici t) t := by
  have hs := Ico_subset_Icc_self ht
  unfold totalDiv
  rw [h.time.mass_add h.spatial hs, h.spatial_integral hs, add_assoc, neg_add_cancel, add_zero]
  exact (h.cell.weighted b.weight_cont.continuousOn).integral_right ht

/-- Exact time integration, valid also for a degenerate time interval. -/
theorem conservation (h : b.RegularFlux F) :
    b.mass (F .t) b.stop = b.mass (F .t) b.start + b.volume (totalDiv F) + b.edge F := by
  have hi : IntervalIntegrable (b.collar F) MeasureTheory.volume b.start b.stop :=
    (show ContinuousOn (b.collar F) (uIcc b.start b.stop) by
      rw [uIcc_of_le b.time]; exact h.collar_cont).intervalIntegrable
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (f' := fun t => b.mass (totalDiv F) t + b.collar F t)
    b.time (h.joint .t).mass_cont (fun t ht =>
      (h.rate ⟨ht.1.le,ht.2⟩).mono Ioi_subset_Ici_self) (h.total.time_integrable.add hi)
  rw [intervalIntegral.integral_add h.total.time_integrable hi] at eq
  rw [volume, edge]
  linarith only [eq]


theorem signed (h : b.RegularFlux F) (hf : b.Joint f)
    (eq : b.On (fun x => totalDiv F x + f x = g x)) :
    b.mass (F .t) b.stop + b.volume f =
      b.mass (F .t) b.start + b.volume g + b.edge F := by
  have he : b.volume (fun x => totalDiv F x + f x) = b.volume g := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le b.time]
    intro s hs
    apply setIntegral_congr_fun measurableSet_Icc
    exact fun z hz => congrArg (b.weight z * ·) (eq s hs z hz)
  rw [h.total.volume_add hf] at he
  rw [h.conservation, ← he]
  ring

theorem estimate (h : b.RegularFlux F) (hf : b.Joint f) (hg : b.Joint g)
    (le : b.On (fun x => totalDiv F x + f x ≤ g x)) :
    b.mass (F .t) b.stop + b.volume f ≤
      b.mass (F .t) b.start + b.volume g + b.edge F := by
  have he := (h.total.add hf).volume_le hg le
  rw [h.total.volume_add hf] at he
  rw [h.conservation]
  linarith only [he]

end RegularFlux

end Box
end MHDFourCusp.MHD.PressureEnergy
end

