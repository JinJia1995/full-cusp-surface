import MHDFourCusp.TiltedMinimumBudget

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart D HasD Axis db dy)
open Divergence (dt)

/-- The longitudinal derivative of the projected source with its
(K_b) contribution removed. The remaining arguments are state
derivatives and are not derivatives of the spacing. -/
def regularSigmaBase (q : Chart) (p : Point) : ℝ :=
  let f := q.frame p
  let h := q.jet db p
  (-f.ℓ (f.M h.V + f.div h.W + f.low h.U))

theorem sigma_normal_split (q : Chart) (p : Point) (h : PressureWord.Smooth q p) :
    D db (fun y => (q.frame y).σ) p =
      regularSigmaBase q p + ∑ i : Axis,
        (q.frame p).ℓ ((q.frame p).C i (q.frame p).V) * D db (q.K i) p := by
  have hd := (h.valid.σ_D db).value
  rw [hd, PressureRows.Frame.split, PressureRows.Frame.principal,
    PressureRows.Frame.remainder]
  unfold regularSigmaBase
  change _ - _ + -_ = -_ + _
  simp only [map_add, Chart.jet]
  ring

/-- The contribution of the differentiated slope to the compression
rate feeds back with a factor (J). In particular it need not be
estimated by hypothesizing an independent bound on the time slope
of (J) in the regular coefficient. -/
theorem affine_regular_feedback
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (hρ : clockSlopeFactor q t d₀ g x ≠ 0)
    (hs : PressureWord.Smooth q (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let J := q.J ∘ affineClock t d₀ g
    let f := q.frame p
    let a := fun i : Axis => t x * D (dy i) g x
    let l := fun i : Axis => f.ℓ (f.C i f.V)
    let ρ := clockSlopeFactor q t d₀ g x
    let G := g x/ρ
    let β := (∑ i, l i * a i)/ρ
    let Q := G * (regularSigmaBase q p - f.ΛU f.V + ∑ i, l i * D (dy i) J x)
    (1-J x*β) * (-D dt J x) =
      affineBranchRate q t d₀ g x + affineGradientRate q t d₀ g x + J x*Q := by
  let p := affineClock t d₀ g x
  let J := q.J ∘ affineClock t d₀ g
  let f := q.frame p
  let a := fun i : Axis => t x * D (dy i) g x
  let l := fun i : Axis => f.ℓ (f.C i f.V)
  let ρ := clockSlopeFactor q t d₀ g x
  have hJ : DifferentiableAt ℝ q.J p := hs.frame.J.differentiableAt le_rfl
  have hK (i : Axis) : D db (q.K i) p =
      D (dy i) J x - (a i / g x)*D dt J x := by
    have hsym : D db (q.K i) p = D (dy i) q.J p :=
      HasD.commute hs.valid.graph db (dy i)
    have hgrad := PressureRows.entrance_clock_native_gradient
      t dt db (dy i) d₀ g x q.J J ht hb (hy i) hg h0 hgb hn hJ
      (Filter.EventuallyEq.rfl)
    exact hsym.trans hgrad.2.2
  have hσ := sigma_normal_split q p hs
  simp only [hK] at hσ
  have hsplit := affine_rate_split q t d₀ g x ht hb hy hg h0 hgb hn hρ hs
  change (-D dt J x) = affineBranchRate q t d₀ g x + affineGradientRate q t d₀ g x +
    J x * ((g x/ρ)*(D db (fun y => (q.frame y).σ) p - f.ΛU f.V)) at hsplit
  rw [hσ] at hsplit
  change (1-J x*((∑ i, l i*a i)/ρ)) * (-D dt J x) =
    affineBranchRate q t d₀ g x + affineGradientRate q t d₀ g x +
      J x * ((g x/ρ)*(regularSigmaBase q p - f.ΛU f.V + ∑ i, l i * D (dy i) J x))
  change _ = affineBranchRate q t d₀ g x + affineGradientRate q t d₀ g x +
    J x * ((g x/ρ) * (regularSigmaBase q p +
      ∑ i, l i * (D (dy i) J x - (a i/g x)*D dt J x) - f.ΛU f.V)) at hsplit
  simp only [Fin.sum_univ_two] at hsplit ⊢
  have hρ' : ρ ≠ 0 := hρ
  linear_combination (norm := field_simp [hn, hρ'] <;> ring) hsplit

/-- Absorption leaves the leading branch rate untouched. The cost
of the slope feedback is a regular coefficient, not another
coefficient of the logarithmic loss. -/
theorem regular_feedback_bound {r k Q j β B L M : ℝ}
    (hj : 0 < j) (hhalf : |j*β| ≤ 1/2)
    (hr : (1-j*β)*r = k + j*Q)
    (hQ : |Q| ≤ B) (hk : |k| ≤ L) (hβ : |β| ≤ M) :
    |r-k| ≤ j*(2*(B+M*L)) := by
  have hp : (1/2 : ℝ) ≤ 1-j*β := by linarith only [le_abs_self (j*β),hhalf]
  have he : (1-j*β)*(r-k) = j*(Q+β*k) := by linear_combination hr
  have habs := congrArg abs he
  simp only [abs_mul, abs_of_pos hj, abs_of_nonneg (by linarith only [hp] : 0 ≤ 1-j*β)] at habs
  have hβk : |β*k| ≤ M*L := by
    rw [abs_mul]
    exact mul_le_mul hβ hk (abs_nonneg _) ((abs_nonneg _).trans hβ)
  have hs := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hQ hβk)) hj.le
  have ht := mul_le_mul_of_nonneg_right hp (abs_nonneg (r-k))
  linarith only [habs,hs,ht]

/-- A bound for the actual regular coefficient that uses only the
remaining source and lower-order multiplier bounds. It does not
require an input bound for the time derivative of spacing. -/
theorem affine_regular_bound_without_time
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : DifferentiableAt ℝ g x) (h0 : D dt g x = 0) (hgb : D db g x = 0)
    (hn : g x ≠ 0) (hρ : clockSlopeFactor q t d₀ g x ≠ 0)
    (hs : PressureWord.Smooth q (affineClock t d₀ g x))
    (B L M : ℝ)
    (hk : |affineBranchRate q t d₀ g x + affineGradientRate q t d₀ g x| ≤ L)
    (hcoeff :
      let p := affineClock t d₀ g x
      let f := q.frame p
      let J := q.J ∘ affineClock t d₀ g
      let a := fun i : Axis => t x * D (dy i) g x
      let l := fun i : Axis => f.ℓ (f.C i f.V)
      let ρ := clockSlopeFactor q t d₀ g x
      let β := (∑ i, l i * a i)/ρ
      |J x*β| ≤ 1/2 ∧ |β| ≤ M ∧
      |(g x/ρ) * (regularSigmaBase q p - f.ΛU f.V + ∑ i, l i * D (dy i) J x)| ≤ B) :
    |affineRegularRate q t d₀ g x| ≤ 2*(B+M*L) := by
  obtain ⟨hhalf,hβ,hQ⟩ := hcoeff
  have hj : 0 < (q.J ∘ affineClock t d₀ g) x := hs.valid.positive
  have hf := affine_regular_feedback q t d₀ g x ht hb hy hg h0 hgb hn hρ hs
  dsimp only at hf
  have hbound := regular_feedback_bound hj hhalf hf
    hQ hk hβ
  have hsplit := affine_rate_split q t d₀ g x ht hb hy hg h0 hgb hn hρ hs
  dsimp only at hsplit
  rw [hsplit, add_sub_cancel_left, abs_mul, abs_of_pos hj] at hbound
  exact le_of_mul_le_mul_left hbound hj
end MHDFourCusp.MHD.PressureWord.Top
