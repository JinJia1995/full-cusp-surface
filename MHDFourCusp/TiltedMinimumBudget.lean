import MHDFourCusp.EntranceNormalState
import MHDFourCusp.PressureMinimum
import MHDFourCusp.ActiveMinimumBudget
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology
open PressureRows (Chart D HasD Axis db dy)
open PressureEnergy (Box event)
open Divergence (dt)

/-- Three separate parts of the actual pulled spacing rate. The clock
is not absorbed into the definition of the spatial gradients. -/
def clockSlopeFactor (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) : ℝ :=
  1 + ∑ i : Axis, (t x * D (dy i) g x) * (q.frame (affineClock t d₀ g x)).d i

def affineBranchRate (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) : ℝ :=
  let f := q.frame (affineClock t d₀ g x)
  (g x / clockSlopeFactor q t d₀ g x) * (-f.ΛU f.R)

def affineGradientRate (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) : ℝ :=
  let p := affineClock t d₀ g x
  let f := q.frame p
  let J := q.J ∘ affineClock t d₀ g
  (g x / clockSlopeFactor q t d₀ g x) *
    (f.σ * D db J x - ∑ i : Axis, f.d i * D (dy i) J x)

def affineRegularRate (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) : ℝ :=
  let p := affineClock t d₀ g x
  let f := q.frame p
  (g x / clockSlopeFactor q t d₀ g x) *
    (D db (fun y => (q.frame y).σ) p - f.ΛU f.V)

theorem affine_rate_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (hρ : clockSlopeFactor q t d₀ g x ≠ 0)
    (hs : PressureWord.Smooth q (affineClock t d₀ g x)) :
    let J := q.J ∘ affineClock t d₀ g
    (-D dt J x) = affineBranchRate q t d₀ g x + affineGradientRate q t d₀ g x +
      J x * affineRegularRate q t d₀ g x := by
  let p := affineClock t d₀ g x
  let J := q.J ∘ affineClock t d₀ g
  let f := q.frame p
  let ρ := clockSlopeFactor q t d₀ g x
  have hh : ρ * D dt J x = g x * (f.ΛU f.R + J x * f.ΛU f.V - f.σ * D db J x +
      (∑ i : Axis, f.d i * D (dy i) J x) - J x * D db (fun y => (q.frame y).σ) p) :=
    affine_spacing_state_balance q t d₀ g x ht hb hy hg h0 hgb hn hs
  have hv := congrArg (fun u : ℝ => -u / ρ) hh
  dsimp only at hv
  have hz : - (ρ * D dt J x) / ρ = -D dt J x := by
    field_simp [show ρ ≠ 0 from hρ]
    <;> ring
  change -D dt J x = _
  rw [← hz, hv]
  change _ = (g x / ρ) * (-f.ΛU f.R) + (g x / ρ) *
    (f.σ * D db J x - ∑ i : Axis, f.d i * D (dy i) J x) +
    J x * ((g x / ρ) * (D db (fun y => (q.frame y).σ) p - f.ΛU f.V))
  field_simp [show ρ ≠ 0 from hρ]
  <;> ring

/-- Apart from the branch term the only nonregular pointwise loss is
a half-power, provided the spatial derivatives are on the fixed cut. -/
theorem affine_gradient_rate_bound
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (G P B : ℝ) (hG : |g x / clockSlopeFactor q t d₀ g x| ≤ G)
    (hB : 0 ≤ B)
    (hP : let f := q.frame (affineClock t d₀ g x)
      |f.σ| + ∑ i, |f.d i| ≤ P)
    (hJ : let J := q.J ∘ affineClock t d₀ g
      |D db J x| ≤ B * Real.sqrt (J x) ∧
      ∀ i : Axis, |D (dy i) J x| ≤ B * Real.sqrt (J x)) :
    |affineGradientRate q t d₀ g x| ≤
      G * P * B * Real.sqrt (q.J (affineClock t d₀ g x)) := by
  let f := q.frame (affineClock t d₀ g x)
  let J := q.J ∘ affineClock t d₀ g
  let M := B * Real.sqrt (J x)
  obtain ⟨hb,hy⟩ : |D db J x| ≤ M ∧ ∀ i : Axis, |D (dy i) J x| ≤ M := hJ
  have hM : 0 ≤ M := mul_nonneg hB (Real.sqrt_nonneg _)
  have hG' := (abs_nonneg _).trans hG
  have hb' : |f.σ * D db J x| ≤ |f.σ| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hy' (i : Axis) : |f.d i * D (dy i) J x| ≤ |f.d i| * M := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)
  have hsum : |∑ i : Axis, f.d i * D (dy i) J x| ≤ (∑ i : Axis, |f.d i|) * M := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hy' i)
  have hstep : |f.σ * D db J x - ∑ i : Axis, f.d i * D (dy i) J x| ≤ P * M := by
    calc
      _ ≤ |f.σ * D db J x| + |∑ i : Axis, f.d i * D (dy i) J x| := abs_sub _ _
      _ ≤ |f.σ| * M + (∑ i : Axis, |f.d i|) * M := add_le_add hb' hsum
      _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hP hM
  unfold affineGradientRate
  dsimp only
  change |(g x / clockSlopeFactor q t d₀ g x) *
    (f.σ * D db J x - ∑ i : Axis, f.d i * D (dy i) J x)| ≤ _
  -- Preserve the tested absolute value, including the actual lapse.
  rw [abs_mul]
  calc
    _ ≤ G * (P * M) := mul_le_mul hG hstep (abs_nonneg _) hG'
    _ = _ := by dsimp [M,J,Function.comp_def]; ring

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology
open PressureRows (Chart D HasD Axis db dy)
open PressureEnergy (Box event vec Space)
open Divergence (dt)
open scoped ContDiff

/-- The minimum is over the same compact label set at every time.
The clamp is only a continuous extension for the minimum calculus. -/
def cutLevel (b : Box) (J : Point → ℝ) (s : ℝ) (z : Cell b) :=
  J (event s z)

def cutMinimum (b : Box) (J : Point → ℝ) (s : ℝ) : ℝ :=
  sInf (range (cutLevel b J s))

theorem cutSpacingSlab (b : Box) (J : Point → ℝ) {a : ℝ} (ha : a < b.start)
    (hC : ∀ s ∈ Icc a b.stop, ∀ z : Cell b, ContDiffAt ℝ 1 J (event s z)) :
    ∃ L R : ℝ → Cell b → ℝ,
      Spacing.Slab L R (cutMinimum b J) b.start b.stop ∧
        ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b,
          L s z = J (event s z) ∧ R s z = D dt J (event s z) := by
  let τ : ℝ → ℝ := fun t => max a (min t b.stop)
  have hτ (s : ℝ) : τ s ∈ Icc a b.stop :=
    ⟨le_max_left _ _, max_le (ha.le.trans b.time) (min_le_right _ _)⟩
  have hτeq (s : ℝ) (hs : s ∈ Icc b.start b.stop) : τ s = s :=
    by simp only [τ, min_eq_left hs.2, max_eq_right (ha.le.trans hs.1)]
  let F : ℝ × Cell b → Point := fun p => event (τ p.1) p.2
  have hc : Continuous F := PressureEnergy.Box.event_cont.comp
    ((continuous_const.max (continuous_fst.min continuous_const)).prodMk
      continuous_snd.subtype_val)
  let L : ℝ → Cell b → ℝ := fun s z => J (event (τ s) z)
  let R : ℝ → Cell b → ℝ := fun s z => D dt J (event (τ s) z)
  have hCp (p : ℝ × Cell b) : ContDiffAt ℝ 1 J (F p) := hC _ (hτ p.1) p.2
  refine ⟨L, R, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact continuous_iff_continuousAt.mpr fun p =>
      (hCp p).continuousAt.comp (f := F) hc.continuousAt
  · apply continuous_iff_continuousAt.mpr
    intro p
    have ho := (PressureEnergy.Graph.FrameC1.partial0 .t (hCp p)).continuousAt
    have he : (fun x => PressureEnergy.partialD .t J x) =ᶠ[𝓝 (F p)]
        D dt J := by
      filter_upwards [(hCp p).eventually (by simp)] with x hx
      exact PressureEnergy.partial_eq (hx.differentiableAt le_rfl) .t
    exact (ho.congr he).comp (f := F) hc.continuousAt
  · intro s hs z
    have hj := (hC s ⟨ha.le.trans hs.1,hs.2.le⟩ z).differentiableAt le_rfl
    have he : HasDerivAt (fun u => event u z) dt s := by
      simpa only [one_smul] using
        ((hasDerivAt_id' s).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
    have hh := hj.hasFDerivAt.comp_hasDerivAt s he
    change HasDerivAt (fun u => J (event (τ u) z)) (D dt J (event (τ s) z)) s
    rw [hτeq s (Ico_subset_Icc_self hs)]
    exact hh.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds (ha.trans_le hs.1) hs.2] with u hu
      have hτu : τ u = u := by simp only [τ, min_eq_left hu.2.le, max_eq_right hu.1.le]
      rw [hτu]; rfl)
  · intro s hs
    letI : Nonempty (Cell b) := ⟨⟨b.lo, left_mem_Icc.mpr b.sides⟩⟩
    have hlev : Continuous (cutLevel b J s) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (hC s ⟨ha.le.trans hs.1,hs.2⟩ z).continuousAt.comp (f := fun z : Cell b => event s z)
        (PressureEnergy.Box.event_cont.comp (continuous_const.prodMk continuous_subtype_val)).continuousAt
    have he : L s = cutLevel b J s := by
      funext z
      simp only [L, cutLevel, hτeq s hs]
    rw [he, cutMinimum]
    exact (isCompact_range hlev).isLeast_sInf (range_nonempty _)
  · intro s hs z
    simp only [L, R, hτeq s hs, and_self]

end MHDFourCusp.MHD.PressureWord.Top

namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology
open PressureRows (Chart D HasD Axis db dy)
open PressureEnergy (Box event vec Space)
open Divergence (dt)

/-- Fermat on one spatial line at fixed tilted time. At a periodic
seam the local-minimum hypothesis uses the continued periodic line. -/
theorem directional_zero_at_cut_min {J : Point → ℝ} (x v : Point)
    (hd : DifferentiableAt ℝ J x)
    (hlocal : IsLocalMin (fun r : ℝ => J (x + r • v)) 0) :
    D v J x = 0 := by
  let L := fun r : ℝ => x + r • v
  have hL : HasDerivAt L v 0 := by
    simpa only [L, one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hL0 : L 0 = x := by simp [L]
  have hJ : HasFDerivAt J (fderiv ℝ J x) (L 0) := by
    simpa only [hL0] using hd.hasFDerivAt
  have h := hJ.comp_hasDerivAt 0 hL
  exact h.deriv.symm.trans hlocal.deriv_eq_zero

theorem affine_gradient_at_interior_cut_min
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (hJ : DifferentiableAt ℝ (q.J ∘ affineClock t d₀ g) x)
    (hb : IsLocalMin (fun r : ℝ => (q.J ∘ affineClock t d₀ g) (x + r • db)) 0)
    (hy : ∀ i : Axis, IsLocalMin (fun r : ℝ =>
      (q.J ∘ affineClock t d₀ g) (x + r • dy i)) 0) :
    affineGradientRate q t d₀ g x = 0 := by
  simp only [affineGradientRate,
    directional_zero_at_cut_min x db hJ hb,
    fun i => directional_zero_at_cut_min x (dy i) hJ (hy i),
    mul_zero, Finset.sum_const_zero, sub_zero]

theorem event_add_label_axis (s : ℝ) (z : Space) (j : Fin 3) (r : ℝ) :
    event s (z + r • (Pi.single j (1 : ℝ) : Space)) =
      event s z + r • Cartesian.e (some j : Index) := by
  simp only [event, map_add, map_smul, Cartesian.spatial_single, add_assoc]

/-- A transverse period of the actual pressure graph is inherited by
the pulled spacing. The clock map commutes with the period exactly. -/
theorem affine_spacing_periodic
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (v : Point)
    (ht : t v = 0) (hg : Function.Periodic g v)
    (hΦ : Function.Periodic q.Φ v) :
    Function.Periodic (q.J ∘ affineClock t d₀ g) v := by
  have hJ : Function.Periodic q.J v := by
    intro x
    have he : (fun y => q.Φ (y+v)) = q.Φ := funext hΦ
    change D db q.Φ (x+v) = D db q.Φ x
    rw [D, ← fderiv_comp_add_right v, he]
    rfl
  intro x
  change q.J (affineClock t d₀ g (x+v)) = q.J (affineClock t d₀ g x)
  have hF : affineClock t d₀ g (x+v) = affineClock t d₀ g x + v := by
    simp only [affineClock, PressureRows.clockChange, map_add, ht, add_zero, hg x]
    abel
  rw [hF]
  exact hJ _

theorem periodic_cut_direction_zero
    (J : Point → ℝ) (b : Box) (s : ℝ) (z : Cell b) (i : Axis)
    (hd : DifferentiableAt ℝ J (event s z))
    (hper : Function.Periodic J (b.shift i))
    (hmin : ∀ y : Cell b, J (event s z) ≤ J (event s y)) :
    D (dy i) J (event s z) = 0 := by
  let x := event s z
  let l := b.lo i.succ - (z : Space) i.succ
  let p := b.hi i.succ - b.lo i.succ
  let line := fun r : ℝ => J (x + r • dy i)
  have hp : 0 < p := sub_pos.mpr (b.period i)
  have hperiod : Function.Periodic line p := by
    intro r
    change J (x + (r+p) • dy i) = J (x + r • dy i)
    rw [add_smul, ← add_assoc]
    exact hper (x + r • dy i)
  have hline (r : ℝ) (hr : r ∈ Icc l (l+p)) : J x ≤ line r := by
    let y : Space := (z : Space) + r • (Pi.single i.succ (1 : ℝ) : Space)
    have hy : y ∈ Icc b.lo b.hi := by
      have hj (j : Fin 3) : b.lo j ≤ y j ∧ y j ≤ b.hi j := by
        by_cases he : j = i.succ
        · subst j
          have hey : y i.succ = (z : Space) i.succ + r := by simp [y]
          rw [hey]
          dsimp [l,p] at hr
          exact ⟨by linarith only [hr.1], by linarith only [hr.2]⟩
        · have hey : y j = (z : Space) j := by simp [y,Pi.single_apply,Ne.symm he]
          rw [hey]
          exact ⟨z.property.1 j,z.property.2 j⟩
      exact ⟨fun j => (hj j).1,fun j => (hj j).2⟩
    let y' : Cell b := ⟨y,hy⟩
    have he : event s y' = x + r • dy i := event_add_label_axis s z i.succ r
    have hh := hmin y'
    rw [he] at hh
    exact hh
  have hglobal (r : ℝ) : J x ≤ line r := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico hp r l
    rw [← (hperiod.zsmul n).sub_eq r]
    exact hline _ (Ico_subset_Icc_self hn)
  apply directional_zero_at_cut_min _ _ hd
  exact Eventually.of_forall fun r => by simpa only [zero_smul,add_zero] using hglobal r

theorem longitudinal_cut_direction_zero
    (J : Point → ℝ) (b : Box) (s : ℝ) (z : Cell b)
    (hd : DifferentiableAt ℝ J (event s z))
    (hlo : b.lo 0 < (z : Space) 0) (hhi : (z : Space) 0 < b.hi 0)
    (hmin : ∀ y : Cell b, J (event s z) ≤ J (event s y)) :
    D db J (event s z) = 0 := by
  apply directional_zero_at_cut_min _ _ hd
  filter_upwards [Ioo_mem_nhds (sub_neg.mpr hlo) (sub_pos.mpr hhi)] with r hr
  let y : Space := (z : Space) + r • (Pi.single 0 (1 : ℝ) : Space)
  have hy : y ∈ Icc b.lo b.hi := by
    have hj (j : Fin 3) : b.lo j ≤ y j ∧ y j ≤ b.hi j := by
      by_cases he : j = 0
      · subst j
        have hey : y 0 = (z : Space) 0 + r := by simp [y]
        rw [hey]
        exact ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
      · have hey : y j = (z : Space) j := by simp [y,Pi.single_apply,Ne.symm he]
        rw [hey]
        exact ⟨z.property.1 j,z.property.2 j⟩
    exact ⟨fun j => (hj j).1,fun j => (hj j).2⟩
  let y' : Cell b := ⟨y,hy⟩
  have he : event s y' = event s z + r • db := event_add_label_axis s z 0 r
  have hh := hmin y'
  rw [he] at hh
  simpa only [zero_smul,add_zero] using hh

/-- The minimum on a full periodic cut has zero spatial gradient,
as long as the collar excludes its two nonperiodic faces. -/
theorem affineGradient_zero_of_active
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (b : Box) (s : ℝ) (z : Cell b)
    (hJ : DifferentiableAt ℝ (q.J ∘ affineClock t d₀ g) (event s z))
    (hper : ∀ i : Axis, Function.Periodic (q.J ∘ affineClock t d₀ g) (b.shift i))
    (hlo : b.lo 0 < (z : Space) 0) (hhi : (z : Space) 0 < b.hi 0)
    (hmin : ∀ y : Cell b, cutLevel b (q.J ∘ affineClock t d₀ g) s z ≤
      cutLevel b (q.J ∘ affineClock t d₀ g) s y) :
    affineGradientRate q t d₀ g (event s z) = 0 := by
  let J := q.J ∘ affineClock t d₀ g
  have hb : D db J (event s z) = 0 := longitudinal_cut_direction_zero J b s z hJ hlo hhi hmin
  have hy (i : Axis) : D (dy i) J (event s z) = 0 :=
    periodic_cut_direction_zero J b s z i hJ (hper i) hmin
  have hb' : D db (q.J ∘ affineClock t d₀ g) (event s z) = 0 := hb
  have hy' (i : Axis) : D (dy i) (q.J ∘ affineClock t d₀ g) (event s z) = 0 := hy i
  simp only [affineGradientRate, hb', hy', mul_zero, Finset.sum_const_zero, sub_zero]

/-- A strict positive-spacing collar excludes the two normal faces.
The transverse faces of the representative cell are glued by
periodicity, not excluded by a collar. -/
theorem affine_active_from_collar
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (b : Box) (s room k : ℝ) (z : Cell b)
    (hD : DifferentiableAt ℝ (q.J ∘ affineClock t d₀ g) (event s z))
    (hper : ∀ i : Axis, Function.Periodic (q.J ∘ affineClock t d₀ g) (b.shift i))
    (hcollar : ∀ y : Cell b, b.weight y < 1 →
      room < cutLevel b (q.J ∘ affineClock t d₀ g) s y)
    (hbranch : ∀ y : Cell b, cutLevel b (q.J ∘ affineClock t d₀ g) s y ≤ room →
      k ≤ affineBranchRate q t d₀ g (event s y))
    (hm : IsLeast (range (cutLevel b (q.J ∘ affineClock t d₀ g) s))
      (cutMinimum b (q.J ∘ affineClock t d₀ g) s))
    (hz : cutLevel b (q.J ∘ affineClock t d₀ g) s z =
      cutMinimum b (q.J ∘ affineClock t d₀ g) s)
    (hroom : cutMinimum b (q.J ∘ affineClock t d₀ g) s ≤ room) :
    k ≤ affineBranchRate q t d₀ g (event s z) ∧ 0 ≤ affineGradientRate q t d₀ g (event s z) := by
  have hzroom := hz.trans_le hroom
  have hw : ¬ b.weight z < 1 := fun hlt => (not_lt_of_ge hzroom) (hcollar z hlt)
  have hl : b.lo 0 < (z : Space) 0 := by
    rcases (z.property.1 0).eq_or_lt with he|he
    · exfalso
      apply hw
      simp [PressureEnergy.Box.weight, ← he, b.left]
    · exact he
  have hr : (z : Space) 0 < b.hi 0 := by
    rcases (z.property.2 0).eq_or_lt with he|he
    · exfalso
      apply hw
      simp [PressureEnergy.Box.weight, he, b.right]
    · exact he
  have hgrad := affineGradient_zero_of_active q t d₀ g b s z hD hper hl hr
    (fun y => hz.trans_le (hm.2 ⟨y,rfl⟩))
  exact ⟨hbranch z hzroom, hgrad.ge⟩

/-- Quantitative inputs on one actual positive prefix, with the
boundary sign needed only at active labels. This last condition also
permits an inward drift at a boundary minimum. -/
structure AffineCutRates (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (b : Box) (km kp L S W room : ℝ) : Prop where
  time : t dt = 1
  label : t db = 0
  side : ∀ i : Axis, t (dy i) = 0
  valid : ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b,
    let x := event s z
    PressureWord.Smooth q (affineClock t d₀ g x) ∧ DifferentiableAt ℝ g x ∧
      D dt g x = 0 ∧ D db g x = 0 ∧ 0 < g x ∧ 0 < clockSlopeFactor q t d₀ g x
  branch : ∀ s ∈ Ico b.start b.stop, ∀ z : Cell b,
    0 ≤ affineBranchRate q t d₀ g (event s z) ∧ affineBranchRate q t d₀ g (event s z) ≤ kp
  gradient : ∀ s ∈ Ico b.start b.stop, ∀ z : Cell b,
    let x := event s z
    |affineGradientRate q t d₀ g x| ≤ L * Real.sqrt (q.J (affineClock t d₀ g x))
  regular : ∀ s ∈ Ico b.start b.stop, ∀ z : Cell b,
    let x := event s z
    let m := cutMinimum b (q.J ∘ affineClock t d₀ g) s
    |affineRegularRate q t d₀ g x| ≤ S + W/Real.sqrt m
  active : ∀ s ∈ Ico b.start b.stop,
    let J := q.J ∘ affineClock t d₀ g
    cutMinimum b J s ≤ room →
    ∀ z : Cell b, cutLevel b J s z = cutMinimum b J s →
      km ≤ affineBranchRate q t d₀ g (event s z) ∧
        0 ≤ affineGradientRate q t d₀ g (event s z)

/-- Produce the actual tilted clock and the pointwise split together.
All lower-rate assumptions are used only on a minimizing label; the
upper half-power loss is permitted throughout the cut. -/
theorem affineCutBudget
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (b : Box)
    {a km kp L S W room c : ℝ} (ha : a < b.start)
    (hC : ∀ s ∈ Icc a b.stop, ∀ z : Cell b,
      ContDiffAt ℝ 1 (q.J ∘ affineClock t d₀ g) (event s z))
    (h : AffineCutRates q t d₀ g b km kp L S W room)
    (hkm : 0 < km) (hkp : 0 ≤ kp) (hL : 0 ≤ L) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hc : 0 < c) (hcap : c + S*room + W*Real.sqrt room ≤ km)
    (hentry : cutMinimum b (q.J ∘ affineClock t d₀ g) b.start < room)
    (hinit : cutMinimum b (q.J ∘ affineClock t d₀ g) b.start ≤ 1) :
    let J := q.J ∘ affineClock t d₀ g
    let m := cutMinimum b J
    Time.Clock m b.start b.stop c ∧
      ∀ s ∈ Ico b.start b.stop, ∃ ν,
        HasDerivWithinAt m ν (Ici s) s ∧ ν ≤ -c ∧
        ∀ z : Cell b,
          (max 0 (-D dt J (event s z)) / J (event s z) ≤
            (kp / km) * (-ν / m s) + (L + (1 + kp/km)*W) / Real.sqrt (m s) +
              S * (1 + kp / km)) ∧
          max 0 (D dt J (event s z)) / J (event s z) ≤ (L+W) / Real.sqrt (m s) + S := by
  let J := q.J ∘ affineClock t d₀ g
  let m := cutMinimum b J
  obtain ⟨F,R,hslab,hmatch⟩ := cutSpacingSlab b J ha hC
  have hj (s : ℝ) (hs : s ∈ Icc b.start b.stop) (z : Cell b) : 0 < J (event s z) :=
    (h.valid s hs z).1.valid.positive
  have hpos (s : ℝ) (hs : s ∈ Icc b.start b.stop) (z : Cell b) : 0 < F s z := by
    rw [(hmatch s hs z).1]
    exact hj s hs z
  have hrate (s : ℝ) (hs : s ∈ Ico b.start b.stop) (z : Cell b) :
      let x := event s z
      (-R s z) = affineBranchRate q t d₀ g x + affineGradientRate q t d₀ g x +
        J x * affineRegularRate q t d₀ g x := by
    have ht := Ico_subset_Icc_self hs
    obtain ⟨hst,hg,h0,hgb,hgn,hρ⟩ := h.valid s ht z
    rw [(hmatch s ht z).2]
    exact affine_rate_split q t d₀ g (event s z) h.time h.label h.side hg h0 hgb
      hgn.ne' hρ.ne' hst
  have hactive (s : ℝ) (hs : s ∈ Ico b.start b.stop) (hsRoom : m s ≤ room)
      (z : Cell b) (hz : F s z = m s) : km ≤ -R s z + S * m s + W*Real.sqrt (m s) := by
    let x := event s z
    have ht := Ico_subset_Icc_self hs
    have hJm : J x = m s := ((hmatch s ht z).1).symm.trans hz
    obtain ⟨hb,hgrad⟩ := h.active s hs hsRoom z hJm
    have hjx : 0 < J x := hj s ht z
    have hm : 0 < m s := hJm ▸ hjx
    have he : (S + W/Real.sqrt (m s))*J x = S*m s + W*Real.sqrt (m s) := by
      rw [hJm, add_mul]
      congr 1
      rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hm).ne', mul_assoc,
        Real.mul_self_sqrt hm.le]
    have herr := mul_le_mul_of_nonneg_left
      ((neg_le_neg (h.regular s hs z)).trans (neg_abs_le _)) hjx.le
    change J x * -(S + W/Real.sqrt (m s)) ≤ J x * affineRegularRate q t d₀ g x at herr
    rw [mul_neg, mul_comm (J x) (S + W/Real.sqrt (m s)), he] at herr
    have hRate := hrate s hs z
    change -R s z = affineBranchRate q t d₀ g x + affineGradientRate q t d₀ g x +
      J x * affineRegularRate q t d₀ g x at hRate
    rw [hJm] at herr hRate
    linarith only [hb,hgrad,herr,hRate]
  obtain ⟨hclock,hroom⟩ := clockOfActiveRate hslab b.time hc hS hW hcap hentry hinit hpos hactive
  refine ⟨hclock,?_⟩
  intro s hs
  have ht := Ico_subset_Icc_self hs
  obtain ⟨z,hz,_,hν⟩ := Spacing.minimum_right_derivative hslab hs
  have hac := hactive s hs (hroom s ht).le z hz
  have hsD := mul_le_mul_of_nonneg_left (hroom s ht).le hS
  have hsQ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hroom s ht).le) hW
  refine ⟨R s z,hν,by linarith only [hcap,hsD,hsQ,hac],?_⟩
  intro w
  let x := event s w
  have hmin : m s ≤ J x := by
    rw [← (hmatch s ht w).1]
    exact (hslab.least s ht).2 ⟨w,rfl⟩
  let T := S + W/Real.sqrt (m s)
  have hreg : |affineRegularRate q t d₀ g x| ≤ T := h.regular s hs w
  have herr := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hreg) (hj s ht w).le
  obtain ⟨hBranchNonneg,hUpper⟩ := h.branch s hs w
  have hGradient := (le_abs_self (affineGradientRate q t d₀ g x)).trans (h.gradient s hs w)
  have hGradientNeg := (neg_le_neg (h.gradient s hs w)).trans
    (neg_abs_le (affineGradientRate q t d₀ g x))
  have herrNeg := mul_le_mul_of_nonneg_left
    ((neg_le_neg hreg).trans (neg_abs_le _)) (hj s ht w).le
  change 0 ≤ affineBranchRate q t d₀ g x at hBranchNonneg
  change affineBranchRate q t d₀ g x ≤ kp at hUpper
  change affineGradientRate q t d₀ g x ≤ L * Real.sqrt (J x) at hGradient
  change -(L * Real.sqrt (J x)) ≤ affineGradientRate q t d₀ g x at hGradientNeg
  have hRate := hrate s hs w
  change -R s w = affineBranchRate q t d₀ g x + affineGradientRate q t d₀ g x +
    J x * affineRegularRate q t d₀ g x at hRate
  have hpt : -R s w ≤ kp + L * Real.sqrt (J x) + T * J x := by
    change J x * affineRegularRate q t d₀ g x ≤ J x * T at herr
    rw [mul_comm T (J x)]
    linarith only [herr,hUpper,hGradient,hRate]
  have hNeg : R s w ≤ L * Real.sqrt (J x) + T * J x := by
    change J x * (-T) ≤ J x * affineRegularRate q t d₀ g x at herrNeg
    rw [mul_neg] at herrNeg
    rw [mul_comm T (J x)]
    linarith only [hBranchNonneg,hGradientNeg,herrNeg,hRate]
  rw [← (hmatch s ht w).2]
  simpa only [neg_neg] using
    (minimumWeightedRates (hclock.pos s ht) hmin hkm hkp hL hS hW hac hpt
      (by simpa only [neg_neg] using hNeg))

/-- Follow a fixed exterior label in the actual affine clock. The
collar drift needs no interior compression estimate and no regular
native rectangle containing the whole tilted graph. -/
theorem affine_label_drift
    (u : Point → ℝ) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (z : Space) {s₀ s₁ G C : ℝ} (hs : s₀ ≤ s₁)
    (ht : t dt = 1) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (hg : ∀ s ∈ Icc s₀ s₁, DifferentiableAt ℝ g (event s z) ∧
      D dt g (event s z) = 0 ∧ |g (event s z)| ≤ G)
    (hu : ∀ s ∈ Icc s₀ s₁, DifferentiableAt ℝ u (affineClock t d₀ g (event s z)) ∧
      |D dt u (affineClock t d₀ g (event s z))| ≤ C) :
    |u (affineClock t d₀ g (event s₁ z)) - u (affineClock t d₀ g (event s₀ z))| ≤
      G*C*(s₁-s₀) := by
  let F := affineClock t d₀ g
  let f := fun s => u (F (event s z))
  have hder (s : ℝ) (h : s ∈ Icc s₀ s₁) :
      HasDerivAt f (g (event s z) * D dt u (F (event s z))) s := by
    obtain ⟨hgd,hgt,_⟩ := hg s h
    have hF : HasD (event s z) dt F (g (event s z) • dt) := by
      simpa only [F, affineClock, add_zero] using
        (PressureRows.clockChange_time t dt g (event s z) hgd ht hgt).add
          (HasD.const (event s z) dt d₀)
    have hD := (HasD.eval (hu s h).1 (g (event s z) • dt)).comp (z := event s z)
      (a := dt) (f := F) hF
    have htime : HasDerivAt (fun s => event s z) dt s := by
      simpa only [one_smul] using
        ((hasDerivAt_id' s).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
    have hh := hD.diff.hasFDerivAt.comp_hasDerivAt s htime
    change HasDerivAt f (D dt (fun x => u (F x)) (event s z)) s at hh
    rw [hD.value] at hh
    simpa only [D, map_smul, smul_eq_mul] using hh
  have hnorm (s : ℝ) (h : s ∈ Icc s₀ s₁) : ‖deriv f s‖ ≤ G*C := by
    rw [(hder s h).deriv, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hg s h).2.2 (hu s h).2 (abs_nonneg _) hG
  have hw := (convex_Icc (𝕜 := ℝ) s₀ s₁).norm_image_sub_le_of_norm_deriv_le
    (fun s h => (hder s h).differentiableAt) hnorm
    (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  simpa only [f, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs), F] using hw

end MHDFourCusp.MHD.PressureWord.Top
