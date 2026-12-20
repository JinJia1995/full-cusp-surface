import FiniteSpeed
import PreReference
import EarlyFlow

/-!
# Boundary terms on the fixed cell before the restart

The transverse widths give a common period. In the longitudinal
direction the two faces stay outside the region that can be reached
from the initial perturbation. We compare the fields on a slightly
larger time interval to obtain equality of germs even at time zero.
-/
namespace Cusp.Reg
open Set Filter Frame Normal SimpleWave Strip
open scoped Topology

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}

theorem transverse_of_period (ax : Axes e t a y θ l lo up R)
    (low high : Point n) (s r : ℝ)
    (same : ∀ i, i ≠ ax.k → high i - low i = up i - lo i)
    {U V : D → E} (pu : ∀ i, Function.Periodic U (ax.period i))
    (pv : ∀ i, Function.Periodic V (ax.period i)) :
    Cone.Transverse low high (Axes.origin e t) ax.L ax.k s r U V := by
  intro τ _ j hj z w pair
  obtain ⟨i,rfl⟩ := (ax.full j).resolve_left hj
  have shift : liftCell low high (Axes.origin e t) ax.L τ w -
      liftCell low high (Axes.origin e t) ax.L τ z = ax.period i := by
    unfold StripNorm.cellPair at pair
    rw [liftCell,liftCell,pair,same _ hj,map_add,map_smul,add_sub_add_left_eq_sub,
      add_sub_cancel_left]
    rfl
  exact shift.symm ▸ And.intro (pu i) (pv i)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq κ] [Fintype κ]
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {ν : ℝ} {U V : D → E}

theorem Geometry.early_faces (geo : Geometry ax pre b A ν) {p d h ε : ℝ}
    (he : 0 < ε) (hh : h ∈ Icc 0 pre.stop)
    (left : pre.lo ax.k < p-(d+ν*pre.stop)) (right : p+(d+ν*pre.stop) < pre.up ax.k)
    (widths : ∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i)
    (sol : Tube ax pre (-ε) (h+ε) U) (ref : Tube ax pre (-ε) (h+ε) V)
    (outside : ∀ z, θ z = 0 → d ≤ |l z-p| → U z = V z) :
    ∀ s ∈ Icc 0 h, Faces (liftCell pre.lo pre.up (Axes.origin e t) ax.L s) U V := by
  intro s hs j z w pair
  by_cases hj : j = ax.k
  · subst j
    let X := liftCell pre.lo pre.up (Axes.origin e t) ax.L s
    have initial : (0 : ℝ) ∈ Ioo (-ε) (h+ε) :=
      ⟨neg_neg_of_pos he,add_pos_of_nonneg_of_pos hh.1 he⟩
    have face (u : Icc pre.lo pre.up) (far : d+ν*s < |u.val ax.k-p|) :
        U =ᶠ[𝓝 (X u)] V := by
      have clock : θ (X u) = s := by simp [X,liftCell,Axes.origin,ax.time,ax.horizontal]
      have pos : l (X u) = u.val ax.k := by simp [X,liftCell,Axes.origin,ax.fixed,ax.read]
      apply geo.outside sol ref initial outside
      · rw [clock]
        exact ⟨initial.1.trans_le hs.1,hs.2.trans_lt (lt_add_of_pos_right _ he)⟩
      · rwa [clock,pos,sub_zero,abs_of_nonneg hs.1]
    unfold StripNorm.cellPair at pair
    have shift := congrFun pair ax.k
    simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] at shift
    have travel := mul_le_mul_of_nonneg_left (hs.2.trans hh.2) geo.nonneg
    refine Or.inl ⟨face z ?_,face w ?_⟩
    · linarith only [shift,w.property.2 ax.k,left,travel,neg_le_abs (z.val ax.k-p)]
    · linarith only [shift,z.property.1 ax.k,right,travel,le_abs_self (w.val ax.k-p)]
  · exact Or.inr (transverse_of_period ax pre.lo pre.up 0 h widths sol.per ref.per
      s hs j hj z w pair)

end Cusp.Reg
