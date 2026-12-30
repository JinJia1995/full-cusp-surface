import MHDFourCusp.PressureCurrent
import Dissipation
import SquareRoot

/-!
# Finite-strip energy inequality for the MHD pressure multiplier

The input is the ordinary periodic solution in a pressure chart.
For any commuted column we require the five unprojected rows with
their given sources, and the differentiated transverse gauge. For the
original column we deduce these equations directly from the solution.

The estimate keeps the square arising from the normal multiplier and
the two state squares arising from compression. The normal collar
integral retains its sign. The two transverse face integrals cancel.
We separate the source, transverse derivative and spacing errors so
that bounds from the other energies can be supplied independently.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureEnergy
open Cusp Set MeasureTheory

namespace Box

theorem mass_const_mul (b : Box) (r : ℝ) (f : Point → ℝ) (t : ℝ) :
    b.mass (fun x => r * f x) t = r * b.mass f t := by
  simp only [mass, mul_left_comm _ r, integral_const_mul]

theorem mass_nonneg {b : Box} {f : Point → ℝ} (h : b.On (fun x => 0 ≤ f x))
    {t : ℝ} (ht : t ∈ Icc b.start b.stop) : 0 ≤ b.mass f t :=
  setIntegral_nonneg measurableSet_Icc fun z hz =>
    mul_nonneg (sq_nonneg _) (h t ht z hz)

theorem Joint.const_mul {b : Box} {f : Point → ℝ} (h : b.Joint f) (r : ℝ) :
    b.Joint (fun x => r * f x) := ContinuousOn.mul continuousOn_const h

end Box

namespace Graph

def upper (g : Graph) (v : Point → Col) (e : Point → Errors) (L : ℝ) (x : Point) :=
  g.errors v e x + g.cost v x + g.compensation v L x

def rate (g : Graph) (v : Point → Col) (b : Box) (t : ℝ) :=
  b.mass (totalDiv (g.current v)) t + b.collar (g.current v) t

end Graph

namespace Solution
open PressureRows (Chart)

structure Commuted (b : Box) (q : Chart) (cut : ℝ → ℝ)
    (v : Point → Col) (e : Point → Errors) : Prop extends Slab b q cut where
  regular : b.On (Graph.ColumnC1 v)
  periodic : ∀ i, Function.Periodic v (b.shift i)
  equation : b.On (fun x => Column.Raw (coeff (q.frame x)) (Graph.diff v x) (e x))
  gauge : b.On (fun x => ∀ i j, q.e.ℓ ((Graph.diff v x (.y i)).w j) = 0)

/-- Only pointwise coefficient bounds are required for the integrated
inequality. δ is the cutoff length for the multiplier. The spatial
cutoff χ is specified separately in b. -/
structure Bounds (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν δ c L : ℝ) : Prop where
  test : 0 ≤ ν
  small : ν * δ ≤ 1/48
  positive : 0 ≤ c
  speed : b.On (fun x => ∀ j, axis (q.U x) j ≤ 2)
  slope : b.On (fun x => ∀ i, |q.K i x| ≤ 1)
  amplitude : b.On (fun x => |cut (x (some 0))| ≤ 2*δ)
  growing : b.On (fun x => 0 ≤ deriv cut (x (some 0)))
  compression : b.On ((graph q cut ν).Compression c L)

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {v : Point → Col} {e : Point → Errors}
  {ν δ c L : ℝ}

/-- No extra equation is needed at the original column. -/
theorem Slab.commuted (h : Slab b q cut) :
    Commuted b q cut (column q) (fun z => source (q.frame z)) where
  toSlab := h
  regular := (h.original 0).col
  periodic := h.periodic_column
  equation := fun t ht z hz => raw_column (h.valid t ht z hz) cut 0
  gauge := fun t ht z hz => gauge (h.valid t ht z hz)

namespace Commuted

theorem strip (h : Commuted b q cut v e) (ν : ℝ) :
    Graph.StripData b (graph q cut ν) v where
  frame := h.frame ν
  col := h.regular
  paired := h.periodic_frame
  matched := h.periodic

theorem smooth (h : Commuted b q cut v e) (ν : ℝ) :
    b.On ((graph q cut ν).Smooth v) :=
  fun t ht z hz => (h.frame ν t ht z hz).smooth (h.regular t ht z hz)

theorem local_balance (h : Commuted b q cut v e) (ν : ℝ) :
    b.On (fun x => (graph q cut ν).balance v x (e x)) :=
  fun t ht z hz => commuted_balance (h.valid t ht z hz) (h.smooth ν t ht z hz)
    (h.equation t ht z hz) (h.gauge t ht z hz)

theorem signed_balance (h : Commuted b q cut v e) (ν : ℝ) :
    let g := graph q cut ν
    g.energy v b b.stop + b.volume (g.signed v) =
      g.energy v b b.start +
      b.volume (fun x => g.errors v e x + g.fields.cross (g.Z v) x) +
      b.edge (g.current v) :=
  (h.strip ν).identity (h.local_balance ν)

theorem spatial_flux (h : Commuted b q cut v e) (ν : ℝ) {t : ℝ}
    (ht : t ∈ Icc b.start b.stop) :
    let g := graph q cut ν
    b.mass (spaceDiv (g.current v)) t = -b.collar (g.current v) t :=
  (h.strip ν).regular.spatial_integral ht

theorem rate (h : Commuted b q cut v e) (ν : ℝ) {t : ℝ} (ht : t ∈ Ico b.start b.stop) :
    let g := graph q cut ν
    HasDerivWithinAt (g.energy v b) (g.rate v b t) (Ici t) t :=
  (h.strip ν).regular.rate ht

theorem upper (h : Commuted b q cut v e) (ν L : ℝ) :
    b.Joint ((graph q cut ν).upper v e L) :=
  let s := h.strip ν
  ((s.errors (h.local_balance ν)).add s.cost).add (s.compensation L)

theorem comparison (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L) :
    let g := graph q cut ν
    b.On (fun x => 1/2 * g.reference v x ≤ g.current v .t x ∧
      g.current v .t x ≤ 3/2 * g.reference v x) := by
  intro g t ht z hz
  have hc := time_flux (h.valid t ht z hz) (h.smooth ν t ht z hz) (a.speed t ht z hz)
    (a.slope t ht z hz) a.test (a.amplitude t ht z hz) a.small
  rw [g.current_eq v]
  exact ⟨hc.1, hc.2.1⟩

theorem energy_bounds (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L)
    {t : ℝ} (ht : t ∈ Icc b.start b.stop) :
    let g := graph q cut ν
    1/2 * b.mass (g.reference v) t ≤ g.energy v b t ∧
      g.energy v b t ≤ 3/2 * b.mass (g.reference v) t := by
  have hs := h.strip ν
  have hr := hs.reference
  have ht' := hs.regular.joint .t
  have hc := h.comparison a
  have hl := (hr.const_mul (1/2)).mass_le ht' (fun s ht z hz => (hc s ht z hz).1) ht
  have hu := ht'.mass_le (hr.const_mul (3/2)) (fun s ht z hz => (hc s ht z hz).2) ht
  rw [b.mass_const_mul] at hl hu
  exact ⟨hl,hu⟩

theorem nonneg (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L)
    {t : ℝ} (ht : t ∈ Icc b.start b.stop) :
    let g := graph q cut ν
    0 ≤ g.energy v b t ∧ 0 ≤ b.mass (g.damping v c) t := by
  intro g
  have hr : b.On (fun z => 0 ≤ g.reference v z) := by
    intro s hs z hz
    have hf := h.frame ν s hs z hz
    exact mul_nonneg (h.valid s hs z hz).positive.le
      (add_nonneg (hf.nonnegZ v) (hf.nonnegY v))
  refine ⟨(mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (Box.mass_nonneg hr ht)).trans
    (h.energy_bounds a ht).1, Box.mass_nonneg ?_ ht⟩
  exact fun s hs z hz => (h.frame ν s hs z hz).damping_nonneg (h.regular s hs z hz)
    a.positive a.test (a.growing s hs z hz)


theorem pointwise (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L) :
    let g := graph q cut ν
    b.On (fun x => totalDiv (g.current v) x + g.damping v c x ≤ g.upper v e L x) := by
  intro g t ht z hz
  have hq := h.valid t ht z hz
  have hf := h.frame ν t ht z hz
  have he := hf.balance (h.regular t ht z hz) (h.local_balance ν t ht z hz)
  have hd := hf.compare v hq.positive.le (spacing hq cut ν) (a.compression t ht z hz)
  have hc : g.fields.cross (g.Z v) (event t z) ≤ g.cost v (event t z) :=
    (le_abs_self _).trans (cross_cost hq (h.smooth ν t ht z hz) (a.speed t ht z hz)
      (a.slope t ht z hz) a.test (a.amplitude t ht z hz) a.small)
  rw [Graph.upper]
  linarith only [he, hd, hc]

/-- A right derivative suitable for time-dependent weights. The
correction from χ' occurs once, with the sign of the normal flux. -/
theorem differential (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L)
    {t : ℝ} (ht : t ∈ Ico b.start b.stop) :
    let g := graph q cut ν
    HasDerivWithinAt (g.energy v b) (g.rate v b t) (Ici t) t ∧
    g.rate v b t + b.mass (g.damping v c) t ≤
      b.mass (g.upper v e L) t + b.collar (g.current v) t := by
  have ht' := Ico_subset_Icc_self ht
  have hs := h.strip ν
  have hd := hs.damping c
  have hle := (hs.regular.total.add hd).mass_le (h.upper ν L) (h.pointwise a) ht'
  rw [hs.regular.total.mass_add hd ht'] at hle
  refine ⟨h.rate ν ht, ?_⟩
  rw [Graph.rate, add_right_comm]
  exact add_le_add_right hle _

/-- The finite-strip estimate with no time-growth assumption. -/
theorem integrated (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L) :
    let g := graph q cut ν
    g.energy v b b.stop + b.volume (g.damping v c) ≤
      g.energy v b b.start + b.volume (g.errors v e) +
      b.volume (g.cost v) + b.volume (g.compensation v L) + b.edge (g.current v) := by
  have hs := h.strip ν
  have he := hs.errors (h.local_balance ν)
  have hh := hs.regular.estimate (hs.damping c) (h.upper ν L) (h.pointwise a)
  unfold Graph.upper at hh
  rw [(he.add hs.cost).volume_add (hs.compensation L), he.volume_add hs.cost] at hh
  intro g
  unfold Graph.energy
  linarith only [hh]

/-- The same estimate in the unmodified symmetrizer norm. -/
theorem reference (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L) :
    let g := graph q cut ν
    1/2 * b.mass (g.reference v) b.stop + b.volume (g.damping v c) ≤
      3/2 * b.mass (g.reference v) b.start + b.volume (g.errors v e) +
      b.volume (g.cost v) + b.volume (g.compensation v L) + b.edge (g.current v) := by
  intro g
  have hl := (h.energy_bounds a (right_mem_Icc.mpr b.time)).1
  have hr := (h.energy_bounds a (left_mem_Icc.mpr b.time)).2
  linarith only [hl, hr, h.integrated a]

/-- Optional integration against the minimum-spacing clock. The
hypothesis estimates actual spatial source and collar integrals only.
The time derivative of the energy is supplied by `differential`. -/
theorem accumulated (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L)
    {μ : ℝ → ℝ} {r K C ε : ℝ} (hw : Time.Clock μ b.start b.stop r) (hk : 0 ≤ K)
    (h₀ : (graph q cut ν).energy v b b.start ≤ C * ε^2)
    (loads : ∀ t ∈ Ico b.start b.stop,
      let g := graph q cut ν
      b.mass (g.errors v e) t + b.mass (g.cost v) t +
        b.mass (g.compensation v L) t + b.collar (g.current v) t ≤
      K * μ t ^ (-(9:ℝ)/10) * (g.energy v b t + ε^2)) :
    let g := graph q cut ν
    g.energy v b b.stop + b.volume (g.damping v c) + ε^2 ≤
      Real.exp (10 * K / r) * (C + 1) * ε^2 := by
  intro g
  have hs := h.strip ν
  refine Dissipation.accumulate (E := g.energy v b) (W := b.mass (g.damping v c))
    hw hk (hs.regular.joint .t).mass_cont (fun _ ht => (h.nonneg a ht).1)
    (hs.damping c).mass_cont (fun _ ht => (h.nonneg a ht).2) h₀ ?_
  intro t ht
  obtain ⟨hd, hle⟩ := h.differential a ht
  refine ⟨_,hd,hle.trans ?_⟩
  have ht' := Ico_subset_Icc_self ht
  have he := hs.errors (h.local_balance ν)
  unfold Graph.upper
  rw [(he.add hs.cost).mass_add (hs.compensation L) ht', he.mass_add hs.cost ht']
  exact loads t ht

end Commuted

theorem Slab.estimate (h : Slab b q cut) (a : Bounds b q cut ν δ c L) :
    let g := graph q cut ν
    let v := column q
    1/2 * b.mass (g.reference v) b.stop + b.volume (g.damping v c) ≤
      3/2 * b.mass (g.reference v) b.start +
      b.volume (g.errors v (fun z => source (q.frame z))) +
      b.volume (g.cost v) + b.volume (g.compensation v L) + b.edge (g.current v) :=
  h.commuted.reference a

end Solution


/-! ## Charging the two explicit costs to spacing weights -/

namespace Graph

/-- The transverse derivative entering the next-order energy. -/
def last (g : Graph) (v : Point → Col) (x : Point) :=
  g.fields.J x * ∑ i, g.fields.A x (partialD (.y i) (g.Z v) x) (partialD (.y i) (g.Z v) x)

variable {g : Graph} {v : Point → Col} {x : Point} {b : Box}

private theorem young {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    2 * x * y ≤ r ^ (-(9:ℝ)/10) * x^2 + r ^ ((9:ℝ)/10) * y^2 := by
  have hp := Real.rpow_pos_of_pos hr ((9:ℝ)/10)
  rw [neg_div, Real.rpow_neg hr.le]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, ← mul_assoc _ _ (x ^ 2), mul_inv_cancel₀ hp.ne', one_mul]
  linarith only [sq_nonneg (x - r ^ ((9:ℝ)/10) * y)]

namespace FrameC1

theorem last (h : g.FrameC1 x) (hv : ColumnC1 v x) :
    ContinuousAt (g.last v) x := by
  have hd (i) := partial0 (.y i) (h.Z hv)
  have ha : ContDiffAt ℝ 0 g.fields.A x := h.A.of_le (by simp)
  have hy (i) := (ha.clm_apply (hd i)).clm_apply (hd i)
  unfold Graph.last
  simp only [Fin.sum_univ_two]
  exact h.J.continuousAt.mul ((hy 0).add (hy 1)).continuousAt

theorem transverse_bound (h : g.FrameC1 x) (v : Point → Col) {r : ℝ}
    (hr : 0 < r) (hj : 0 ≤ g.fields.J x) :
    g.cost v x ≤ 2 * r ^ (-(9:ℝ)/10) * g.reference v x + r ^ ((9:ℝ)/10) * g.last v x := by
  have hy (i : Fin 2) :
      2 * size (g.fields.U x) (g.Z v x) *
        size (g.fields.U x) (partialD (.y i) (g.Z v) x) ≤
      r ^ (-(9:ℝ)/10) * g.squareZ v x +
      r ^ ((9:ℝ)/10) * g.fields.A x (partialD (.y i) (g.Z v) x) (partialD (.y i) (g.Z v) x) := by
    have hp := young hr (size (g.fields.U x) (g.Z v x))
      (size (g.fields.U x) (partialD (.y i) (g.Z v) x))
    simp only [size, Real.sq_sqrt (ConeSpeed.metric_nonneg h.state _)] at hp ⊢
    exact hp
  have he : g.reference v x = g.fields.J x * (g.squareZ v x + g.squareY v x) := rfl
  rw [he, Graph.cost, Graph.last, Fin.sum_univ_two, Fin.sum_univ_two]
  have hn := mul_nonneg (Real.rpow_pos_of_pos hr (-(9:ℝ)/10)).le (h.nonnegY v)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (hy 0) (hy 1)) hj, mul_nonneg hj hn]

theorem compensation_bound (h : g.FrameC1 x) (v : Point → Col) {r L : ℝ}
    (hr : 0 < r) (h₁ : r ≤ 1) (hj : r ≤ g.fields.J x) (hl : 0 ≤ L) :
    g.compensation v L x ≤ (2 * L^2 + L) * r ^ (-(1:ℝ)/2) * g.reference v x := by
  have hs := SquareRoot.sqrt_to_spacing hr hj
  have hp : 1 ≤ r ^ (-(1:ℝ)/2) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hr h₁
      (by norm_num : -(1:ℝ)/2 ≤ 0)
  have hj₀ := hr.le.trans hj
  have hb : L * g.fields.J x ≤ L * (r ^ (-(1:ℝ)/2) * g.fields.J x) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hj₀ hp) hl
  have hn := mul_nonneg (show 0 ≤ 2 * L^2 by positivity)
    (mul_nonneg (zero_le_one.trans hp) hj₀)
  have hz := add_le_add (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * L^2 by positivity)) hb
  have he : g.reference v x = g.fields.J x * (g.squareZ v x + g.squareY v x) := rfl
  rw [he, Graph.compensation]
  linarith only [mul_le_mul_of_nonneg_right hz (h.nonnegZ v),
    mul_le_mul_of_nonneg_right (hb.trans (le_add_of_nonneg_left hn)) (h.nonnegY v)]

end FrameC1

theorem StripData.last (h : StripData b g v) : b.Joint (g.last v) :=
  Box.Joint.of_at fun t ht z hz => (h.frame t ht z hz).last (h.col t ht z hz)

end Graph

namespace Solution.Commuted
open PressureRows (Chart)

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {v : Point → Col} {e : Point → Errors}
  {ν δ c L ε : ℝ}

/-- A precise bound on the cross term. The unfavorable exponent on
the Z column is paired with the favorable exponent on its derivative. -/
theorem cost_bound (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L)
    {t r : ℝ} (ht : t ∈ Icc b.start b.stop) (hr : 0 < r) :
    let g := graph q cut ν
    b.mass (g.cost v) t ≤ 4 * r ^ (-(9:ℝ)/10) * g.energy v b t +
      r ^ ((9:ℝ)/10) * b.mass (g.last v) t := by
  have hs := h.strip ν
  have hx := hs.reference.const_mul (2 * r ^ (-(9:ℝ)/10))
  have hy := hs.last.const_mul (r ^ ((9:ℝ)/10))
  have hp := hs.cost.mass_le (hx.add hy)
    (fun s hs z hz => (h.frame ν s hs z hz).transverse_bound v hr (h.valid s hs z hz).positive.le)
    ht
  rw [hx.mass_add hy ht, b.mass_const_mul, b.mass_const_mul] at hp
  intro g
  have hm := mul_le_mul_of_nonneg_left (h.energy_bounds a ht).1
    (Real.rpow_pos_of_pos hr (-(9:ℝ)/10)).le
  linarith only [hm,hp]

/-- The square-root loss is only one half power of the minimum
spacing. A lower bound for the spacing is used on this slice alone. -/
theorem spacing_bound (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L)
    {t r : ℝ} (ht : t ∈ Icc b.start b.stop) (hr : 0 < r) (h₁ : r ≤ 1)
    (hj : ∀ z ∈ Icc b.lo b.hi, r ≤ q.J (event t z)) :
    let g := graph q cut ν
    b.mass (g.compensation v L) t ≤ 2 * (2 * L^2 + L) * r ^ (-(1:ℝ)/2) * g.energy v b t := by
  let g := graph q cut ν
  have hs := h.strip ν
  have hl : 0 ≤ L := (abs_nonneg _).trans
    ((a.compression t ht _ (left_mem_Icc.mpr b.sides)).side 0)
  let k := (2 * L^2 + L) * r ^ (-(1:ℝ)/2)
  have hk : 0 ≤ k := by unfold k; positivity
  have hm : b.mass (g.compensation v L) t ≤ b.mass (fun y => k * g.reference v y) t := by
    apply setIntegral_mono_on ((hs.compensation L).integrable ht)
      ((hs.reference.const_mul k).integrable ht) measurableSet_Icc
    exact fun z hz => mul_le_mul_of_nonneg_left
      ((h.frame ν t ht z hz).compensation_bound v hr h₁ (hj z hz) hl) (sq_nonneg _)
  rw [b.mass_const_mul] at hm
  have hw := mul_le_mul_of_nonneg_left (h.energy_bounds a ht).1 hk
  unfold k at hm hw
  dsimp only
  linarith only [hm,hw]


private theorem clock_upper {μ : ℝ → ℝ} {d t : ℝ}
    (hw : Time.Clock μ b.start b.stop d) (ht : t ∈ Icc b.start b.stop) : μ t ≤ 1 := by
  apply le_trans _ hw.initial
  apply Time.nonincrease ht.1 (hw.cont.mono (Icc_subset_Icc le_rfl ht.2))
  intro s hs
  obtain ⟨m,hm,hm'⟩ := hw.falls s ⟨hs.1,hs.2.trans_le ht.2⟩
  exact ⟨m,hm,hm'.trans (neg_nonpos.mpr hw.rate.le)⟩

private theorem combine {r E E' A B L P Q C : ℝ}
    (hr : 0 < r) (h₁ : r ≤ 1) (he : 0 ≤ E) (hl : 0 ≤ L)
    (hc : C ≤ A * r ^ (-(9:ℝ)/10) * (E + ε^2))
    (hp : P ≤ 4 * r ^ (-(9:ℝ)/10) * E + r ^ ((9:ℝ)/10) * E')
    (hq : Q ≤ 2 * (2 * L^2 + L) * r ^ (-(1:ℝ)/2) * E)
    (hv : E' ≤ B * r ^ (-(9:ℝ)/5) * (E + ε^2)) :
    C + P + Q ≤ (A + B + 4 + 2 * (2 * L^2 + L)) * r ^ (-(9:ℝ)/10) * (E + ε^2) := by
  have hs : r ^ ((9:ℝ)/10) * r ^ (-(9:ℝ)/5) = r ^ (-(9:ℝ)/10) := by
    rw [← Real.rpow_add hr]
    norm_num
  have hE : r ^ ((9:ℝ)/10) * E' ≤ B * r ^ (-(9:ℝ)/10) * (E + ε^2) := by
    apply (mul_le_mul_of_nonneg_left hv (Real.rpow_pos_of_pos hr _).le).trans
    rw [← hs]
    exact le_of_eq (by ring)
  have hm := Real.rpow_le_rpow_of_exponent_ge hr h₁
    (show -(9:ℝ)/10 ≤ -(1:ℝ)/2 by norm_num)
  have hq' : Q ≤ 2 * (2 * L^2 + L) * r ^ (-(9:ℝ)/10) * E :=
    hq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) he)
  have hw : 0 ≤ (4 + 2 * (2 * L^2 + L)) * r ^ (-(9:ℝ)/10) * ε^2 := by positivity
  linarith only [hc,hp,hq',hE,hw]

/-- The final two inputs separate the unsolved source estimate and the
next-order estimate. The loss μ^(-9/5) of the last transverse square is
halved by the weighted Young inequality. No bound on the derivative of
an energy, or on the two explicit costs, occurs among these inputs. -/
theorem reduced (h : Commuted b q cut v e) (a : Bounds b q cut ν δ c L)
    {μ : ℝ → ℝ} {d A B C : ℝ} (hw : Time.Clock μ b.start b.stop d)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hj : ∀ t ∈ Ico b.start b.stop, ∀ z ∈ Icc b.lo b.hi, μ t ≤ q.J (event t z))
    (h₀ : (graph q cut ν).energy v b b.start ≤ C * ε^2)
    (sources : ∀ t ∈ Ico b.start b.stop,
      let g := graph q cut ν
      b.mass (g.errors v e) t + b.collar (g.current v) t ≤
        A * μ t ^ (-(9:ℝ)/10) * (g.energy v b t + ε^2))
    (next : ∀ t ∈ Ico b.start b.stop,
      let g := graph q cut ν
      b.mass (g.last v) t ≤ B * μ t ^ (-(9:ℝ)/5) * (g.energy v b t + ε^2)) :
    let g := graph q cut ν
    g.energy v b b.stop + b.volume (g.damping v c) + ε^2 ≤
      Real.exp (10 * (A + B + 4 + 2 * (2 * L^2 + L)) / d) * (C + 1) * ε^2 := by
  have hl : 0 ≤ L := (abs_nonneg _).trans
    ((a.compression _ (left_mem_Icc.mpr b.time) _ (left_mem_Icc.mpr b.sides)).side 0)
  refine h.accumulated a hw (K := A + B + 4 + 2 * (2 * L^2 + L)) (by positivity) h₀ ?_
  intro t ht
  have ht' := Ico_subset_Icc_self ht
  have hr := hw.pos t ht'
  have h₁ := clock_upper hw ht'
  have hc := combine hr h₁ (h.nonneg a ht').1 hl (sources t ht)
    (h.cost_bound a ht' hr) (h.spacing_bound a ht' hr h₁ (hj t ht)) (next t ht)
  dsimp only
  linarith only [hc]

end Solution.Commuted
end MHDFourCusp.MHD.PressureEnergy
end

