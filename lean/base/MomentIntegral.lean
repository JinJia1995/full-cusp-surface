import MomentCost

/-!
# Integrating the tested equations before summing over words

All four estimates have the same factor w, the square of the time
weight. The signed flux and geometric contribution is left as a single
integral. No absolute value is taken on its terms.
-/
namespace Cusp.TopTest
open MeasureTheory
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a μ D H M : ℝ} {p : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
  {w s f g y K B C F Y : ℝ}

omit [Fintype ι] in
theorem major_integral (ι : Type*) (μ D M H : ℝ) (p : ℕ) {s f g y : Ω → ℝ}
    (is : Integrable s m) (ifn : Integrable f m) (ig : Integrable g m) (iy : Integrable y m) :
    Integrable (fun z => major ι μ D M H p (s z) (f z) (g z) (y z)) m ∧
    (∫ z, major ι μ D M H p (s z) (f z) (g z) (y z) ∂m) =
      major ι μ D M H p (∫ z, s z ∂m) (∫ z, f z ∂m) (∫ z, g z ∂m) (∫ z, y z ∂m) := by
  have i₁ := is.const_mul (2 * μ^(-(4:ℝ)/5))
  have i₂ := (ifn.const_mul (Jet.fineCost ι M H)).const_mul (μ^(-(1:ℝ)/5))
  have i₃ := (ig.const_mul (Jet.roughCost ι M H)).const_mul (μ^((4:ℝ)/5))
  have i₄ := is.const_mul (μ^(-(7:ℝ)/10))
  have i₅ := iy.const_mul (H*M*μ^(-(13:ℝ)/10))
  have i₆ := (i₄.add i₅).const_mul ((p:ℝ)*D)
  refine ⟨((i₁.add i₂).add i₃).add i₆,?_⟩
  unfold major
  have h₁ := integral_add ((i₁.add i₂).add i₃) i₆
  have h₂ := integral_add (i₁.add i₂) i₃
  have h₃ := integral_add i₁ i₂
  have h₄ := integral_add i₄ i₅
  simp only [Pi.add_apply] at h₁ h₂
  rw [h₁, h₂, h₃, integral_const_mul ((p:ℝ)*D), h₄]
  simp only [integral_const_mul]

structure Moments (m : Measure Ω) (μ w F K B C Y : ℝ) (p : ℕ) (j : Ω → Jet ι E) : Prop where
  state : Integrable (fun z => (j z).stateSquare) m
  fine : Integrable (fun z => (j z).fineRows) m
  rough : Integrable (fun z => (j z).roughRows) m
  transverse : Integrable (fun z => (j z).transverseSquare) m
  energy : w * (∫ z, (j z).stateSquare ∂m) ≤ K * F^2
  corrected : w * (∫ z, (j z).fineRows ∂m) ≤ B * μ^(-(3:ℝ)/5) * F^2
  rows : w * (∫ z, (j z).roughRows ∂m) ≤ C * μ^(-(8:ℝ)/5) * F^2
  gain : 0 < p → w * (∫ z, (j z).transverseSquare ∂m) ≤ Y * μ^((3:ℝ)/5) * F^2

theorem Moments.rest_le {j : Ω → Jet ι E} (h : Moments m μ w F K B C Y p j)
    (hm : 0 < μ) (h1 : μ ≤ 1) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (hp : ∀ z, (j z).p = p)
    (hg : ∀ z, Equivalence.Bounds (j z).c a M)
    (hs : ∀ z v, Equivalence.Compare H ((j z).A v v) (‖v‖^2))
    (hl : ∀ z, μ ≤ (j z).c.J) (hi : ∀ z, (j z).c.J ≤ 1)
    (hd : ∀ z, |(j z).dJ .t| ≤ D) (hχ : ∀ z, (j z).χ^2 ≤ 1)
    (ir : Integrable (fun z => (j z).rest) m) (ib : Integrable (fun z => (j z).fluxRest) m) :
    w * (∫ z, (j z).rest ∂m) ≤
      pairCost ι D M H p K B C Y * (μ^(-(4:ℝ)/5)*F^2) + w * (∫ z, (j z).fluxRest ∂m) := by
  obtain ⟨im,he⟩ := major_integral ι μ D M H p h.state h.fine h.rough h.transverse
  have hu := integral_mono ir (im.add ib) (fun z => by
    have hx := (j z).rest_upper (hg z) (hs z) hm (hl z) (hi z) (hd z) (hχ z)
    rw [hp z] at hx
    exact hx)
  rw [integral_add' im ib,he] at hu
  refine (mul_le_mul_of_nonneg_left hu hw).trans ?_
  rw [mul_add]
  exact add_le_add (major_cost ι hm h1 hD hM hH hK hY h.energy h.corrected h.rows h.gain) le_rfl

end
end Cusp.TopTest
