import MHDFourCusp.LowerMatrixScale

/-!
# Persistence of exterior separation

Assume only the quadratic lower bound on the entering slice and
the upper bound on the compression rate throughout a regular prefix.
Even at distance Δ ε² the initial spacing is much larger than the
possible change on a time interval of length 2 ε⁵⁰.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


open PressureEnergy (Box Space event vec)
open Top (Tube dJ)

variable {b : Box} {u : State} {r R D c₀ ε Δ a k t : ℝ} {z : Space}

theorem label (t : ℝ) (z : Space) : event t z (some 0) = z 0 := by
  simp [event,vec,Cartesian.e]

theorem change (h : Tube b q cut u r R D c₀) (ht : t ∈ Icc b.start b.stop)
    (hz : z ∈ Icc b.lo b.hi) :
    q.J (event b.start z) - (1+1/20)*c₀ * (t-b.start) ≤ q.J (event t z) := by
  rcases ht.1.eq_or_lt with he|he
  · simp [he]
  have hd (s) (hs : s ∈ Icc b.start t) :
      HasDerivAt (fun v => q.J (event v z)) (dJ q (event s z) .t) s := by
    have hv : HasDerivAt (fun v => event v z) (vec .t) s := by
      simpa only [one_smul] using
        ((hasDerivAt_id' s).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
    have hf := ((h.smooth s ((Icc_subset_Icc_right ht.2) hs) z hz).valid.J_D 0).diff
    rw [dJ,PressureEnergy.partial_eq hf]
    exact hf.hasFDerivAt.comp_hasDerivAt s hv
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope _ _ he
    (HasDerivAt.continuousOn hd) (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hn := h.narrow s ⟨hs.1.le,hs.2.le.trans ht.2⟩ z hz
  have hi := (le_div_iff₀ (sub_pos.mpr he)).mp
    ((neg_le.mp hn).trans_eq hs')
  linarith only [hi]

def Face (b : Box) (q : Chart) (a : ℝ) : Prop :=
  ∀ z ∈ Icc b.lo b.hi, a * (z 0)^2 ≤ q.J (event b.start z)

def floor (a Δ : ℝ) := a*Δ^2/2

theorem floor_pos (ha : 0 < a) (hd : 0 < Δ) : 0 < floor a Δ := by
  unfold floor
  positivity

theorem eventually_short (ha : 0 < a) (hd : 0 < Δ) (k : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (1+1/20)*k*2*ε^47 ≤ floor a Δ := by
  have hh : ContinuousAt (fun ε : ℝ => (1+1/20)*k*2*ε^47) 0 := by fun_prop
  have he := hh.eventually_lt (continuousAt_const (y := floor a Δ))
    (by simpa using floor_pos ha hd)
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

theorem exterior (h : Tube b q cut u r R D (k*ε))
    (ha : 0 < a) (hd : 0 < Δ) (he : 0 < ε) (hf : Face b q a)
    (hs : (1+1/20)*k*2*ε^47 ≤ floor a Δ)
    (ht : b.stop-b.start ≤ 2*ε^50) :
    Exterior b q (Δ*ε^2) (floor a Δ * ε^4) := by
  intro t ht' z hz hl
  rw [label] at hl
  have hi : a * (Δ*ε^2)^2 ≤ q.J (event b.start z) := by
    have hh := pow_le_pow_left₀ (by positivity) hl.le 2
    rw [sq_abs] at hh
    exact (mul_le_mul_of_nonneg_left hh ha.le).trans (hf z hz)
  have hw : (1+1/20)*(k*ε)*(t-b.start) ≤ floor a Δ * ε^4 := by
    refine (mul_le_mul_of_nonneg_left ((sub_le_sub_right ht'.2 b.start).trans ht)
      (mul_nonneg (by norm_num) h.rate.le)).trans ?_
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hs (pow_nonneg he.le 4))
    ring
  have hh := change h ht' hz
  unfold floor at hw ⊢
  linarith only [hi,hw,hh]

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
