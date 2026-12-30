import MHDFourCusp.TiltedJointLast
import FullCuspModel

/-!
# Comparing two half-open histories at their first contact

The same label is followed at the same physical time, not at the same
clock reading. Both clocks may stop at a zero. We never evaluate a
chart at its endpoint, and need no differentiability of a minimum.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set Filter Topology

/-- The entire trace is retained, including labels outside the contact set. -/
structure History (Y : Type*) [TopologicalSpace Y] (i : Family) (ε : ℝ) where
  T : ℝ
  positive : 0 < T
  J : ℝ → Y → ℝ
  m : ℝ → ℝ
  G : Y → ℝ
  last : LastSpacing i ε 0 T J m G

namespace History
variable {Y : Type*} [TopologicalSpace Y] {i : Family} {ε : ℝ}
  {p r : History Y i ε} {g h : ℝ} {y : Y}

/-- Agreement only on the open overlap in physical time. -/
def Agree (p r : History Y i ε) (g h : ℝ) (y : Y) : Prop :=
  ∀ s ∈ Ioo 0 p.T, ∀ t ∈ Ioo 0 r.T, s*g = t*h → p.J s y = r.J t y

theorem Agree.symm (eq : p.Agree r g h y) : r.Agree p h g y :=
  fun t ht s hs e => (eq s hs t ht e.symm).symm

/-- Take the trace from the lower of the two tops. -/
theorem Agree.compare (eq : p.Agree r g h y) (hg : 0 < g) (hh : 0 < h)
    (ord : p.T*g ≤ r.T*h) :
    clockFactor i*ε*(r.T-p.T*g/h) ≤ p.G y - r.G y ∧
    p.G y - r.G y ≤ fastFactor i*ε*(r.T-p.T*g/h) := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[<] p.T) (𝓝 p.T) := nhdsWithin_le_nhds
  have d := (tendsto_const_nhds (x := r.T)).sub ((hs.mul_const g).div_const h)
  have w := (p.last.limit.tendsto_at y).sub_const (r.G y)
  have pair : ∀ᶠ s : ℝ in 𝓝[<] p.T,
      clockFactor i*ε*(r.T-s*g/h) ≤ p.J s y-r.G y ∧
      p.J s y-r.G y ≤ fastFactor i*ε*(r.T-s*g/h) := by
    filter_upwards [Ioo_mem_nhdsLT p.positive] with s hs'
    have ht : s*g/h ∈ Ioo 0 r.T :=
      ⟨div_pos (mul_pos hs'.1 hg) hh,
        (div_lt_iff₀ hh).mpr ((mul_lt_mul_of_pos_right hs'.2 hg).trans_le ord)⟩
    rw [eq s hs' _ ht (div_mul_cancel₀ _ hh.ne').symm]
    exact r.last.cone _ ⟨ht.1.le,ht.2⟩ y
  exact ⟨le_of_tendsto_of_tendsto (d.const_mul _) w (pair.mono fun _ h' => h'.1),
    le_of_tendsto_of_tendsto w (d.const_mul _) (pair.mono fun _ h' => h'.2)⟩

/-- In particular no competing graph extends strictly above a contact.
The second assertion is quantitative even for two distinct tilted tops. -/
theorem Agree.at_contact (eq : p.Agree r g h y) (he : 0 < ε)
    (hg : 0 < g) (hh : 1/2 ≤ h) (zero : r.G y = 0) :
    p.T*g ≤ r.T*h ∧ p.G y ≤ 2*(fastFactor i*ε)*(r.T*h-p.T*g) := by
  have hh' : 0 < h := by linarith
  have ord : p.T*g ≤ r.T*h := by
    by_contra! bad
    have cmp := (eq.symm.compare hh' hg bad.le).1
    have pos := mul_pos (mul_pos (clockFactor_pos i) he)
      (sub_pos.mpr ((div_lt_iff₀ hg).mpr bad))
    linarith only [zero,cmp,pos,p.last.nonneg y]
  have cmp := (eq.compare hg hh' ord).2
  have hf := mul_pos (fastFactor_pos i) he
  have d : r.T-p.T*g/h ≤ 2*(r.T*h-p.T*g) := by
    apply le_of_mul_le_mul_right _ hh'
    rw [sub_mul,div_mul_cancel₀ _ hh'.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr hh)]
  refine ⟨ord,?_⟩
  linarith only [zero,cmp,mul_le_mul_of_nonneg_left d hf.le]

/-- An untilted trace at one label per transverse fibre suffices to
bound the heights of all other charts on that fibre. -/
theorem Agree.flat_upper (eq : p.Agree r 1 h y) (he : 0 < ε)
    (hh : 0 < h) (hh₂ : h ≤ 2) {hi : ℝ} (ht : p.T ≤ hi)
    (small : p.G y ≤ clockFactor i*ε/2*(hi-p.T)) : r.T*h ≤ hi := by
  by_contra! bad
  have ord : p.T*1 ≤ r.T*h := by simpa using ht.trans bad.le
  have cmp := (eq.compare zero_lt_one hh ord).1
  have gap : (hi-p.T)/2 < r.T-p.T*1/h := by
    rw [mul_one]
    have d : p.T/h < r.T-(hi-p.T)/2 := by
      apply (div_lt_iff₀ hh).mpr
      nlinarith only [bad,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hh₂)]
    linarith only [d]
  linarith only [small,cmp,r.last.nonneg y,
    mul_lt_mul_of_pos_left gap (mul_pos (clockFactor_pos i) he)]

end History
end MHDFourCusp.MHD.PressureWord.Top.Joint
end
