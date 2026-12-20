import Corrected
import LocalEnergy
import Absorption

/-!
# Testing the last-order columns

At a fixed commutation index p counts the time derivatives. We separate
the source into the part growing with p, the terms linear in the last-order
variables, the fine remainders, and the sources with a factor J. All
pairings use the same form as the time density.
-/
namespace Cusp.Coupling
open Column Column.Dir Corrected LocalEnergy
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Values of the three linear terms, or of the three fine remainders. -/
structure Pieces (ι E : Type*) where
  v : E
  compat : ι → E
  k : ι → ℝ

structure Split (e : Errors ι E) (u : Data ι E) (p D : ℝ) (L F : Pieces ι E) : Prop where
  v : e.v = (-p * D) • u.v + L.v + F.v
  compat : ∀ i, e.compat i = L.compat i + F.compat i
  k : ∀ i, e.k i = L.k i + F.k i

/-- The signed bracket is a bounded linear term in the corrected column. -/
theorem bracket_test (A : Form E) (ℓ : E →L[ℝ] ℝ) (H G : E) :
    |2 * A H (ℓ H • G)| ≤ 2 * ‖A‖ * ‖ℓ‖ * ‖G‖ * ‖H‖ ^ 2 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), ← Real.norm_eq_abs]
  calc
    _ ≤ 2 * (‖A H‖ * ‖ℓ H • G‖) :=
      mul_le_mul_of_nonneg_left ((A H).le_opNorm _) (by norm_num)
    _ ≤ 2 * ((‖A‖ * ‖H‖) * ((‖ℓ‖ * ‖H‖) * ‖G‖)) := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (A.le_opNorm _)
        (mul_le_mul_of_nonneg_right (ℓ.le_opNorm _) (norm_nonneg _))
        (by positivity) (by positivity)) (by norm_num)
    _ = _ := by ring

variable [Fintype ι] {c : Coeff ι E} {x : Dir ι → Data ι E} {e : Errors ι E}

def transverse (c : Coeff ι E) (u : Data ι E) := ∑ i, c.C i (c.Y u i)

/-- This identity precedes every norm estimate. In particular p=0
eliminates the mixed term with no hypothesis on the transverse derivatives. -/
theorem sharp (A : Form E) (c : Coeff ι E) (u : Data ι E) (p D : ℝ) :
    2 * A (c.Z u) ((-p * D) • c.M u.v) =
    2 * p * (-D) * A (c.Z u) (c.Z u) + 2 * p * D * A (c.Z u) (transverse c u) := by
  have hm : c.M u.v = c.Z u - transverse c u := (add_sub_cancel_right _ _).symm
  rw [hm, map_smul, smul_eq_mul, map_sub]
  ring

def imageZ (c : Coeff ι E) (F : Pieces ι E) :=
  c.M (F.v + ∑ i, c.C i (F.compat i))

def imageB (c : Coeff ι E) (F : Pieces ι E) (i : ι) :=
  c.M (F.compat i) - F.k i • c.R

def localZ (c : Coeff ι E) (u : Data ι E) (δ : Dir ι → Change ι E) (L : Pieces ι E) :=
  imageZ c L + c.M (c.T u (δ a)) +
    c.J • (c.T u (δ t) + c.σ • c.T u (δ a) + ∑ i, c.D i (c.T u (δ (y i))))

def localB (c : Coeff ι E) (u : Data ι E) (G : E) (L : Pieces ι E) (i : ι) :=
  imageB c L i + c.ℓ (B c u i) • G

def roughZ (c : Coeff ι E) (e : Errors ι E) := c.J • ∑ i, c.C i (c.ehat e i)

def roughB (c : Coeff ι E) (e : Errors ι E) (i : ι) := c.J • c.ehat e i

theorem split_Z (c : Coeff ι E) (u : Data ι E) (δ : Dir ι → Change ι E)
    (p D : ℝ) (L F : Pieces ι E) (hs : Split e u p D L F) :
    c.M (c.Q e u δ) + c.J • c.Q₀ e u δ =
      (-p * D) • c.M u.v + localZ c u δ L + imageZ c F + roughZ c e := by
  unfold Coeff.Q Coeff.Q₀ localZ imageZ roughZ
  simp only [hs.v, hs.compat, map_add, map_smul, Finset.sum_add_distrib, smul_add]
  abel

omit [Fintype ι] in
theorem split_B (c : Coeff ι E) (u : Data ι E) (i : ι)
    (p D : ℝ) (L F : Pieces ι E) (hs : Split e u p D L F) (G : E) :
    c.J • c.ehat e i + c.M (e.compat i) - e.k i • c.R - (-c.ℓ (B c u i)) • G =
    localB c u G L i + imageB c F i + roughB c e i := by
  unfold localB imageB roughB
  rw [hs.compat, hs.k, map_add, add_smul, neg_smul]
  abel

def test (A : Form E) (c : Coeff ι E) (u : Data ι E) (z : E) (f : ι → E) :=
  2 * A (c.Z u) z + ∑ i, 2 * A (B c u i) (f i)

def mixed (A : Form E) (c : Coeff ι E) (u : Data ι E) (p D : ℝ) :=
  2 * p * D * A (c.Z u) (transverse c u)

/-- The two actual differentiated equations tested together at one point.
The input Split is an equality only. Its analytic estimates are separate. -/
theorem tested
    (h : Raw c x e) (hJ : 0 < c.J) (hR : c.M c.R = 0)
    (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R)
    (u : Data ι E) (δ : Dir ι → Change ι E) (b : Dir ι → Curve ι E)
    (hb : ∀ ν, (b ν).Realizes c u (x ν) (δ ν))
    (dR : Dir ι → E) (dJ : Dir ι → ℝ)
    (hR' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).R) (dR ν) 0)
    (hJ' : ∀ ν, HasDerivAt (fun s => ((b ν).coeff s).J) (dJ ν) 0)
    (hℓ : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0) (hw : ∀ i, c.ℓ (u.w i) = 0)
    (p : ℝ) (L F : Pieces ι E) (hs : Split e u p (dJ t) L F) (A : Form E) :
    2 * A (c.Z u) (c.JL (fun ν => deriv (b ν).Z 0)) +
      (∑ i, 2 * A (B c u i) (c.JL (fun ν => deriv (Bcurve (b ν) i) 0))) =
    2 * p * (-(dJ t)) * A (c.Z u) (c.Z u) + mixed A c u p (dJ t) +
      test A c u (localZ c u δ L)
        (localB c u (bracket c (fun ν => (δ ν).V) dR dJ) L) +
      test A c u (imageZ c F) (imageB c F) + test A c u (roughZ c e) (roughB c e) := by
  have hz : c.JL (fun ν => deriv (b ν).Z 0) = c.M (c.Q e u δ) + c.J • c.Q₀ e u δ := by
    simp only [fun ν => (hb ν).derivZ.deriv]
    exact h.state hR hRi u δ
  let G := bracket c (fun ν => (δ ν).V) dR dJ
  have hB (i : ι) : c.JL (fun ν => deriv (Bcurve (b ν) i) 0) =
      localB c u G L i + imageB c F i + roughB c e i := by
    rw [regular_equation h hJ hR hRi u δ b hb dR dJ hR' hJ' i
      (-c.ℓ (B c u i)) (recover_k c u i hJ hℓ hV (hw i))]
    exact split_B c u i p (dJ t) L F hs G
  rw [hz, split_Z c u δ p (dJ t) L F hs]
  unfold test mixed
  simp only [hB, map_add, mul_add, Finset.sum_add_distrib, sharp]
  unfold G
  abel


omit [Fintype ι] in
/-- The estimate is applied in the symmetrizing form itself. -/
theorem form_young (A : Form E) (symm : ∀ x y, A x y = A y x)
    (pos : ∀ x, 0 ≤ A x x) (H V : E) {C : ℝ} (hC : 0 < C) :
    |2 * A H V| ≤ C * A H H + A V V / C := by
  have h := pos (C • H - V)
  have k := pos (C • H + V)
  simp only [map_sub, map_add, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, symm V H] at h k
  apply le_of_mul_le_mul_left _ hC
  rw [← abs_of_pos hC, ← abs_mul]
  rw [abs_of_pos hC, mul_add, mul_div_cancel₀ _ hC.ne']
  exact abs_le.mpr ⟨by linarith only [k], by linarith only [h]⟩

def square (A : Form E) (z : E) (f : ι → E) := A z z + ∑ i, A (f i) (f i)

/-- The constant is unchanged when the whole transverse family is tested.
No comparison with a Euclidean norm is made in this step. -/
theorem test_bound (A : Form E) (symm : ∀ x y, A x y = A y x)
    (pos : ∀ x, 0 ≤ A x x) (c : Coeff ι E) (u : Data ι E)
    (z : E) (f : ι → E) {C : ℝ} (hC : 0 < C)
    (h : square A z f ≤ C^2 * square A (c.Z u) (B c u)) :
    |test A c u z f| ≤ 2 * C * square A (c.Z u) (B c u) := by
  have hz := form_young A symm pos (c.Z u) z hC
  have hi := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => form_young A symm pos (B c u i) (f i) hC)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hi
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at hi
  rw [← div_eq_mul_inv] at hi
  have h' := (abs_add_le _ _).trans (add_le_add hz
    ((Finset.abs_sum_le_sum_abs _ _).trans hi))
  have hq : square A z f / C ≤ C * square A (c.Z u) (B c u) := by
    rw [div_le_iff₀ hC]
    exact h.trans_eq (by ring)
  unfold square at hq ⊢
  unfold test
  apply h'.trans
  rw [add_div] at hq
  linarith only [hq]

theorem defect_bound (A : Form E) (d : E → ℝ) {C : ℝ}
    (hd : ∀ H, |d H| ≤ C * A H H) (z : E) (f : ι → E) :
    |d z + ∑ i, d (f i)| ≤ C * square A z f := by
  rw [square, mul_add, Finset.mul_sum]
  exact (abs_add_le _ _).trans (add_le_add (hd z)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hd (f i))))

end
end Cusp.Coupling
