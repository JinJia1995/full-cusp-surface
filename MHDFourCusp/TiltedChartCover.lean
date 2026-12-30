import MHDFourCusp.TiltedChartCompare
import MHDFourCusp.TiltedChartOpenGap

/-!
# From first contacts on different clocks to a prescribed transverse fibre

Only one small untilted value per transverse fibre is needed. A local
second-derivative test is made in sine coordinates: its function can
lie *below* the terminal spacing and need not specify any minimizing
label. All comparisons of the actual spacings are on open overlaps.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.History
open Cusp FullCover FullLeaves Set Filter Topology

variable {Y : Type*} [TopologicalSpace Y] {i : Family} {ε κ hi μ η : ℝ}
  {flat : History Y i ε} {H : Slope → History Y i ε} {phase : Y → Angles}

def speed (κ : ℝ) (p : Slope) (z : Angles) : ℝ := rate (qCos κ) vSin p z

/-- A test at one time. The time can be strictly before contact. -/
def SliceTest (s : ℝ) (V : Y → ℝ) (phase : Y → Angles) (κ μ η : ℝ) (p : Slope) : Prop :=
  ∃ M : Well.Space → ℝ,
    (∀ y, (∀ j, 1/5 ≤ Real.cos (phase y j)) →
      M (Well.point κ s p (Well.coords (phase y))) ≤ V y) ∧
    (∀ z, Well.inWell z → 0 ≤ M (Well.point κ s p z)) ∧
    (∀ z, Well.inWell z → Well.Jet M κ s μ η p z)

/-- Either an ambient test at the top, or tests on regular slices only.
In the second case even the test functions may depend on the slice. -/
def WellTest (h : History Y i ε) (phase : Y → Angles) (κ μ η : ℝ) (p : Slope) : Prop :=
  SliceTest h.T h.G phase κ μ η p ∨
    ∀ᶠ s in 𝓝[<] h.T, SliceTest s (h.J s) phase κ μ η p

theorem WellTest.gap {h : History Y i ε} {p : Slope} {y z : Y}
    (test : h.WellTest phase κ μ η p) (hk : 0 < κ) (hm : 0 < μ)
    (hy : ∀ j, 1/5 ≤ Real.cos (phase y j)) (hz : ∀ j, 1/5 ≤ Real.cos (phase z j)) :
    (μ*h.T*κ-η)/4 * ‖vSin (phase y) - vSin (phase z)‖^2 ≤ h.G z + h.G y := by
  have both {s : ℝ} {V : Y → ℝ} (hs : 0 < s) (u : SliceTest s V phase κ μ η p) :
      (μ*s*κ-η)/4 * ‖vSin (phase y) - vSin (phase z)‖^2 ≤ V z + V y := by
    obtain ⟨M,upper,nn,jets⟩ := u
    rw [norm_sub_rev,FullCover.norm_sq]
    exact (pair_gap hk hs le_rfl hm (Well.inside hy) (Well.inside hz) nn jets).trans
      (add_le_add (upper z hz) (upper y hy))
  rcases test with top | regular
  · exact both h.positive top
  · have hs : Tendsto (fun s : ℝ => s) (𝓝[<] h.T) (𝓝 h.T) := nhdsWithin_le_nhds
    have L := ((((hs.const_mul μ).mul_const κ).sub_const η).div_const 4).mul_const
      (‖vSin (phase y)-vSin (phase z)‖^2)
    apply le_of_tendsto_of_tendsto L ((h.last.limit.tendsto_at z).add (h.last.limit.tendsto_at y))
    filter_upwards [Ioo_mem_nhdsLT h.positive,regular] with s hs' ok using both hs'.1 ok

/-- A common untilted trace fixes a short window for *every* slope.
There is no lower bound assumed on the time of any tilted contact. -/
theorem window (he : 0 < ε) (hk : 0 < κ) (hκ : κ ≤ 1/12)
    (order : flat.T ≤ hi)
    (thin : ∀ z, ∃ y, (∀ p, speed κ p z = speed κ p (phase y)) ∧
      flat.G y ≤ clockFactor i*ε/2*(hi-flat.T))
    (agree : ∀ p, ‖p‖ ≤ κ → ∀ y, flat.Agree (H p) 1 (speed κ p (phase y)) y)
    {p : Slope} (hp : ‖p‖ ≤ κ) :
    (∀ y, (H p).G y = 0 → flat.T ≤ (H p).T * speed κ p (phase y)) ∧
    (∀ z, (H p).T * speed κ p z ≤ hi) := by
  constructor
  · intro y zero
    simpa only [mul_one] using ((agree p hp y).at_contact he zero_lt_one
      (torus_rate hk hκ hp (phase y)).1 zero).1
  · intro z
    obtain ⟨y,eq,small⟩ := thin z
    rw [eq p]
    obtain ⟨lo,up⟩ := torus_rate hk hκ hp (phase y)
    exact (agree p hp y).flat_upper he ((by norm_num : (0:ℝ) < 1/2).trans_le lo) up order small

/-- Arbitrary choices of first contacts suffice. Their continuity and
the quantitative gap between two graph heights are consequences. -/
theorem last_slices (he : 0 < ε) (hk : 0 < κ) (hκ : κ ≤ 1/12)
    (order : flat.T ≤ hi) (narrow : hi < flat.T*(1+κ/20))
    (thin : ∀ z, ∃ y, (∀ p, speed κ p z = speed κ p (phase y)) ∧
      flat.G y ≤ clockFactor i*ε/2*(hi-flat.T))
    (base : ∀ p, ‖p‖ ≤ κ → ∀ y, flat.Agree (H p) 1 (speed κ p (phase y)) y)
    (agree : ∀ p, ‖p‖ ≤ κ → ∀ r, ‖r‖ ≤ κ → ∀ y,
      (H p).Agree (H r) (speed κ p (phase y)) (speed κ r (phase y)) y)
    (hμ : 0 < μ) (small : η < μ * (flat.T/2) * κ)
    (test : ∀ p, ‖p‖ ≤ κ → (H p).WellTest phase κ μ η p)
    (c : Slope → Y) (zero : ∀ p, ‖p‖ ≤ κ → (H p).G (c p) = 0) :
    LastSlices (qCos κ) vSin (fun p => (H p).T) (phase ∘ c) κ flat.T hi := by
  let s := fun p => (H p).T
  let a := phase ∘ c
  have bounds := fun p hp => window he hk hκ order thin base (p := p) hp
  have first (p) (hp : ‖p‖ ≤ κ) : flat.T ≤ height (qCos κ) vSin s p (a p) :=
    (bounds p hp).1 (c p) (zero p hp)
  have short (p) (hp : ‖p‖ ≤ κ) (z) : height (qCos κ) vSin s p z ≤ hi :=
    (bounds p hp).2 z
  have loc (p) (hp : ‖p‖ ≤ κ) := contact_cos hk hκ flat.positive narrow first short hp
  let D := (μ*(flat.T/2)*κ-η)/4
  have hd : 0 < D := div_pos (sub_pos.mpr small) (by norm_num)
  have hf := mul_pos (fastFactor_pos i) he
  refine ⟨first,short,D⁻¹ * (2*(fastFactor i*ε)),by positivity,?_⟩
  intro p hp r hr
  have half : flat.T/2 ≤ (H p).T := by
    have lo := (bounds p hp).1 (c p) (zero p hp)
    have le : speed κ p (phase (c p)) ≤ 2 := (torus_rate hk hκ hp _).2
    linarith only [lo,mul_le_mul_of_nonneg_left le (H p).positive.le]
  have sep := (test p hp).gap (y := c p) (z := c r) hk hμ (loc p hp) (loc r hr)
  rw [zero p hp,add_zero] at sep
  have sep' : D * ‖vSin (a p)-vSin (a r)‖^2 ≤ (H p).G (c r) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) sep
    unfold D
    gcongr
  have gap := (agree p hp r hr (c r)).at_contact he
    ((by norm_num : (0:ℝ) < 1/2).trans_le (torus_rate hk hκ hp _).1)
    (torus_rate hk hκ hr _).1 (zero r hr)
  rw [mul_assoc,le_inv_mul_iff₀ hd]
  exact sep'.trans gap.2

/-- The phase is the difference from the requested transverse point.
No uniqueness or continuity of the first-contact selection is needed. -/
theorem torus_contact (he : 0 < ε) (hk : 0 < κ) (hκ : κ ≤ 1/12)
    (order : flat.T ≤ hi) (narrow : hi < flat.T*(1+κ/20))
    (thin : ∀ z, ∃ y, (∀ p, speed κ p z = speed κ p (phase y)) ∧
      flat.G y ≤ clockFactor i*ε/2*(hi-flat.T))
    (base : ∀ p, ‖p‖ ≤ κ → ∀ y, flat.Agree (H p) 1 (speed κ p (phase y)) y)
    (agree : ∀ p, ‖p‖ ≤ κ → ∀ r, ‖r‖ ≤ κ → ∀ y,
      (H p).Agree (H r) (speed κ p (phase y)) (speed κ r (phase y)) y)
    (hμ : 0 < μ) (small : η < μ * (flat.T/2) * κ)
    (test : ∀ p, ‖p‖ ≤ κ → (H p).WellTest phase κ μ η p) :
    ∃ p, ‖p‖ < κ ∧ ∃ y, (H p).G y = 0 ∧
      (∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = phase y j) ∧
      ∀ r, ‖r‖ ≤ κ → (H r).T ≤ (H p).T := by
  choose c hc using fun p => (H p).last.contact
  have zero (p) (_ : ‖p‖ ≤ κ) := (hc p).1
  have clocks := last_slices he hk hκ order narrow thin base agree hμ small test c zero
  obtain ⟨p,hp,per,peak⟩ := torus_cover hk hκ flat.positive order narrow clocks
  exact ⟨p,hp,c p,zero p hp.le,per,peak⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.History
end
