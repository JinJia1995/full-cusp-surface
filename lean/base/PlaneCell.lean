import PlaneWindow
import PlaneCut

/-!
# The reference and the cutoff on a period cell

The time and label coordinates are fixed linear forms. The choice of
coordinates is independent of the perturbed solution. The plane wave
makes the transverse periods automatic.
-/
namespace Cusp.SimpleWave
open Strip StripNorm Frame Set Filter
open scoped Topology ContDiff
noncomputable section

variable {ι : Type} {κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ}

/-- A rectangular spatial chart with label endpoints -R and R. -/
structure Axes (e : κ → D) (t a : κ) (y : ι → κ) (θ l : D →L[ℝ] ℝ)
    (lo up : Point n) (R : ℝ) where
  k : Fin (n+1)
  j : ι → Fin (n+1)
  L : Point n →L[ℝ] D
  time : θ (e t) = 1
  fixed : l (e t) = 0
  horizontal : ∀ z, θ (L z) = 0
  read : ∀ z, l (L z) = z k
  normal : L (Pi.single k 1) = e a
  transverse : ∀ i, L (Pi.single (j i) 1) = e (y i)
  distinct : ∀ i, j i ≠ k
  full : ∀ i, i = k ∨ ∃ h, i = j h
  dirs : ∀ i, i ≠ t → i = a ∨ ∃ h, y h = i
  left : lo k = -R
  right : up k = R
  width : ℝ
  positive : 0 < width
  narrow : width ≤ R/2
  fits : ∀ i, width ≤ up i - lo i

namespace Axes
variable (q : Axes e t a y θ l lo up R)

def origin (e : κ → D) (t : κ) (s : ℝ) := s • e t

def point (s : ℝ) (z : Icc lo up) := origin e t s + q.L z.val

def cutoff (z : Icc lo up) := taper R (z.val q.k)

def period (i : ι) := (up (q.j i) - lo (q.j i)) • q.L (Pi.single (q.j i) 1)

theorem continuous : Continuous (Function.uncurry q.point) :=
  (continuous_fst.smul continuous_const).add (q.L.continuous.comp
    (continuous_subtype_val.comp continuous_snd))

theorem velocity (z : Icc lo up) (s : ℝ) : HasDerivAt (fun τ => q.point τ z) (e t) s := by
  simpa only [one_smul] using (((hasDerivAt_id' s).smul_const (e t)).add_const (q.L z.val))

theorem at_point (s : ℝ) (z : Icc lo up) : θ (q.point s z) = s ∧ l (q.point s z) = z.val q.k := by
  simp [point,origin,map_smul,q.horizontal,q.read,q.time,q.fixed]

include q
theorem frame : θ (e a) = 0 ∧ l (e a) = 1 ∧
    (∀ i, θ (e (y i)) = 0) ∧ (∀ i, l (e (y i)) = 0) := by
  refine ⟨by rw [← q.normal,q.horizontal],?_,?_,?_⟩
  · rw [← q.normal,q.read,Pi.single_eq_same]
  · intro i
    rw [← q.transverse,q.horizontal]
  · intro i
    rw [← q.transverse,q.read,Pi.single_eq_of_ne (q.distinct i).symm]

theorem spatial : a ≠ t ∧ ∀ i, y i ≠ t := by
  constructor
  · intro h
    exact zero_ne_one ((q.frame.1.symm.trans (congrArg (θ ∘ e) h)).trans q.time)
  · intro i h
    exact zero_ne_one (((q.frame.2.2.1 i).symm.trans (congrArg (θ ∘ e) h)).trans q.time)

theorem nonempty : Nonempty (Icc lo up) :=
  ⟨⟨lo,le_rfl,fun i => sub_nonneg.mp (q.positive.le.trans (q.fits i))⟩⟩

theorem center : ∃ z : Icc lo up, z.val q.k = 0 := by
  let v : Point n := fun i => if i = q.k then 0 else lo i
  have h : 0 < R := by linarith only [q.positive,q.narrow]
  have hv (i) : lo i ≤ v i ∧ v i ≤ up i := by
    by_cases hi : i = q.k
    · subst i
      simp only [v,if_true,q.left,q.right]
      exact ⟨neg_nonpos.mpr h.le,h.le⟩
    · rw [show v i = lo i from if_neg hi]
      exact ⟨le_rfl,sub_nonneg.mp (q.positive.le.trans (q.fits i))⟩
  exact ⟨⟨v,fun i => (hv i).1,fun i => (hv i).2⟩,if_pos rfl⟩

theorem reach (z : Icc lo up) : |z.val q.k| < 2*R := by
  have h : 0 < R := by linarith only [q.positive,q.narrow]
  have lo' := z.property.1 q.k
  have up' := z.property.2 q.k
  rw [q.left] at lo'
  rw [q.right] at up'
  exact (abs_le.mpr ⟨lo',up'⟩).trans_lt (by linarith)

theorem common_period (i : ι) : θ (q.period i) = 0 ∧ l (q.period i) = 0 := by
  simp [period,map_smul,q.horizontal,q.read,Pi.single_eq_of_ne (q.distinct i).symm]

omit [NormedSpace ℝ E] in
theorem constant_period (Γ : ℝ → E) (ξ speed : ℝ → ℝ) (i : ι) :
    Function.Periodic (planeState ι l θ Γ ξ speed) (q.period i) := by
  intro x
  simp only [planeState,map_add,(q.common_period i).1,(q.common_period i).2,add_zero]

def box (Γ : ℝ → E) (ξ speed : ℝ → ℝ) (t₀ t₁ : ℝ) :
    BoxSetup lo up (graphJ (planeState ι l θ Γ ξ speed) q.point) e t a y
      q.point (planeState ι l θ Γ ξ speed) (planeState ι l θ Γ ξ speed) q.cutoff
      (leftBand q.k R) (rightBand q.k R) t₀ t₁ 0 q.width := by
  have hR : 0 < R := by linarith only [q.positive,q.narrow]
  have h := taper_spec hR
  refine ⟨origin e t,q.L,q.k,q.j,taper R,deriv (taper R),
    fun i => sub_nonneg.mp (q.positive.le.trans (q.fits i)),q.fits,rfl,q.normal,
    q.transverse,q.distinct,q.dirs,q.constant_period Γ ξ speed,q.constant_period Γ ξ speed,
    rfl,by rw [q.left]; exact h.2.1,by rw [q.right]; exact h.2.2.1,
    fun x _ => ((contDiff_infty_iff_deriv.mp h.1).1 x).hasDerivAt,
    (h.1.continuous_deriv (by simp)).continuousOn,taper_rate_off_bands hR q.k,?_,?_⟩
  · intro z hz
    change z.val q.k ≤ -(R/2)
    linarith only [q.left,hz,q.narrow]
  · intro z hz
    change R/2 ≤ z.val q.k
    linarith only [q.right,hz,q.narrow]

end Axes
end
end Cusp.SimpleWave
