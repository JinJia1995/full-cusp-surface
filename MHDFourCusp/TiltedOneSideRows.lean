import ActualRows

set_option autoImplicit false
noncomputable section

namespace Cusp.StripNorm
open Column Column.Dir
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private def zeroCol : Data ι E := ⟨0,0,0,0⟩

def tiltedOneSide (l : ι) (x : Data ι E) : Dir ι → Data ι E
  | .t => zeroCol
  | .a => zeroCol
  | .y i => if i = l then x else zeroCol

private theorem tilted_side_sum {A : Type*} [AddCommMonoid A]
    (l : ι) (x : Data ι E) (F : ι → Data ι E → A)
    (hz : ∀ i, F i zeroCol = 0) :
    (∑ i, F i (tiltedOneSide l x (.y i))) = F l x := by
  rw [Finset.sum_eq_single l]
  · simp only [tiltedOneSide,if_pos rfl,if_true]
  · intro i _ hi
    simp only [tiltedOneSide,if_neg hi,hz]
  · intro h
    exact (h (Finset.mem_univ l)).elim

private theorem zero_s (c : Coeff ι E) : c.s zeroCol = 0 := by
  simp [Coeff.s,zeroCol]

theorem tilted_one_side_fine (c : Coeff ι E) (l : ι) (x : Data ι E) :
    let e := rowError c (tiltedOneSide l x)
    e.v + ∑ i, c.C i (e.compat i) =
      -(c.J • (c.d l • x.v + c.s x • c.Ri l)) - x.j • c.C l c.V := by
  intro e
  let B := ∑ k, x.k k • c.Ri k
  have hv : e.v = c.J • c.D l x.v + c.C l B - c.J • (c.s x • c.Ri l) := by
    dsimp only [e,rowError,Coeff.along]
    rw [tilted_side_sum l x (fun i z => c.D i z.v) (by simp [zeroCol]),
      tilted_side_sum l x (fun i z => c.C i (∑ j, z.k j • c.Ri j)) (by simp [zeroCol]),
      tilted_side_sum l x (fun i z => c.s z • c.Ri i) (by simp [zero_s])]
    simp [tiltedOneSide,zero_s,zeroCol,Coeff.s,B,map_sum]
  have hc (i : ι) : e.compat i = if i = l then -(c.J • x.v + B + x.j • c.V) else 0 := by
    by_cases h : i = l
    · subst i
      simp [e,rowError,tiltedOneSide,B,zeroCol] <;> abel
    · simp [e,rowError,tiltedOneSide,h,zeroCol]
  have hsum : (∑ i, c.C i (e.compat i)) = c.C l (-(c.J • x.v + B + x.j • c.V)) := by
    rw [Finset.sum_eq_single l]
    · rw [hc,if_pos rfl]
    · intro i _ hi
      rw [hc,if_neg hi,map_zero]
    · intro h
      exact (h (Finset.mem_univ l)).elim
  rw [hv,hsum]
  simp only [map_neg,map_add,map_smul,Coeff.C_apply]
  module

theorem tilted_one_side_rough (c : Coeff ι E) (l i : ι) (x : Data ι E) :
    let e := rowError c (tiltedOneSide l x)
    c.ehat e i =
      c.D l (x.w i - x.k i • c.V) +
       if i = l then c.M x.v + c.s x • c.R else 0 := by
  intro e
  have hw : e.w i = c.D l (x.w i) + c.M (tiltedOneSide l x (.y i)).v +
      c.s (tiltedOneSide l x (.y i)) • (c.R+c.J • c.V) - x.k i • c.C l c.V := by
    dsimp only [e,rowError,Coeff.along]
    rw [tilted_side_sum l x (fun j z => c.D j (z.w i)) (by simp [zeroCol]),
      tilted_side_sum l x (fun j z => z.k i • c.C j c.V) (by simp [zeroCol])]
    simp [tiltedOneSide,zeroCol]
  have hk : e.k i = -(c.d l * x.k i) + c.J * c.s (tiltedOneSide l x (.y i)) := by
    dsimp only [e,rowError,Coeff.D₀,Coeff.along]
    rw [tilted_side_sum l x (fun j z => c.d j • z.k i) (by simp [zeroCol])]
    simp [tiltedOneSide,zeroCol,smul_eq_mul]
  rw [Coeff.ehat,hw,hk]
  by_cases h : i = l
  · subst i
    simp only [tiltedOneSide, if_pos rfl, if_true, Coeff.C_apply, map_sub, map_smul,
      smul_add, smul_smul, add_smul, sub_smul, neg_smul]
    module
  · simp only [tiltedOneSide, if_neg h, zero_s, show (zeroCol : Data ι E).v = 0 from rfl,
      map_zero, zero_mul, zero_smul, mul_zero, zero_add, add_zero,
      Coeff.C_apply, map_sub, map_smul, smul_add, smul_smul, add_smul, sub_smul, neg_smul]
    module

end Cusp.StripNorm
#print axioms Cusp.StripNorm.tilted_one_side_fine
#print axioms Cusp.StripNorm.tilted_one_side_rough
