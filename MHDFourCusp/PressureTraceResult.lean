import MHDFourCusp.PressureTraceBoundary

/-!
# First contact and the exact blow-up coefficient

On a half-open regular pressure cell the first singular set consists
of precisely the zero labels of the terminal spacing. The conclusions
use the actual Cartesian solution of the greatest development. The
assumptions on prefixes and on continuation are explicit.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open Top (Tube Cell level μ)
open Hierarchy (direct)
open Sobolev (Embeds path factor)
open scoped ContDiff

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State}
  {r R D c s t A M C L Y : ℝ} {N : ℕ} {β : Word} {z : Space}
open Hierarchy (translate translate_eq in_cell)
open PressureEnergy (line vec)
variable {x : Cell b} {f g v : Cell b → Q} {X : Cell b → ℝ} {K W : Set Q}
variable {d e g₃ : Cell b → Q} {κ j : ℝ}
open Cusp.FullBoundary (Problem Development Greatest)
open PressureRows (db)
variable {P : Problem 2 State} {D₀ : Development P}

def matrix (D₀ : Development P) (q : Chart) (x : Cell b) (t : ℝ) :=
  fderiv ℝ D₀.sol (ray q x t)

structure Dynamics (D₀ : Development P) (b : Box) (q : Chart) (c Y : ℝ)
    (X : Cell b → ℝ) (f v d e g₃ : Cell b → Q) : Prop where
  face : Face b q c Y f v
  spatial : Spatial b q X d e g₃
  compact : IsCompact (zeros f)
  contact : (zeros f).Nonempty ↔ NoGap b q
  lifespan : NoGap b q → μ b q b.start / ((1+1/20)*c) ≤ b.stop-b.start ∧
    b.stop-b.start ≤ μ b q b.start / c
  incoming : ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, ray q x t ∈ D₀.dom
  state_limit : ∀ x : Cell b, Tendsto (fun t => D₀.sol (ray q x t)) (𝓝[<] b.stop) (𝓝 (f x).1)
  singular : ∀ x : Cell b, Tendsto (fun t => ‖matrix D₀ q x t‖) (𝓝[<] b.stop) atTop ↔ x ∈ zeros f
  regular : ∀ x : Cell b, x ∉ zeros f → ∃ A, Tendsto (matrix D₀ q x) (𝓝[<] b.stop) (𝓝 A)
  boundary : ∀ x ∈ zeros f, point b X x ∈ frontier D₀.dom ∧ point b X x ∉ D₀.dom
  cubic : ∀ x ∈ zeros f, Cubic q X f e x
  coefficient : ∀ x ∈ zeros f, Sobolev.poleMatrix q (f x) (v x) ≠ 0 ∧
    Tendsto (fun t => (b.stop-t) • matrix D₀ q x t) (𝓝[<] b.stop)
      (𝓝 (Sobolev.poleMatrix q (f x) (v x)))

def Forms (D₀ : Development P) (b : Box) (q : Chart) (c Y : ℝ) :=
  ∃ X f v d e g₃, Dynamics D₀ b q c Y X f v d e g₃ ∧ (zeros f).Nonempty

namespace Until
variable (w : Until b q c Y)
include w
variable (p : Geometry b q κ j) (hr : NormalRows.Region (symbols q.e) K W)
  (hk : ∀ t ∈ Ico b.start b.stop, ∀ x : Cell b, state q (event t x) ∈ K)
  (a : Realized P b q) (hd : Greatest D₀)
include p hr hk a hd

theorem dynamics : ∃ X f v d e g₃, Dynamics D₀ b q c Y X f v d e g₃ := by
  obtain ⟨f,v,h⟩ := w.face
  obtain ⟨X,d,e,g₃,hs⟩ := w.spatial hr hk
  have he (x : Cell b) : (fun t => fderiv ℝ q.u (q.graph (event t x))) =ᶠ[𝓝[<] b.stop]
      matrix D₀ q x := by
    filter_upwards [Ico_mem_nhdsLT w.before] with t ht
    exact (a.inside hd ht x).2.fderiv_eq (𝕜 := ℝ)
  refine ⟨X,f,v,d,e,g₃,h,hs,h.compact,h.contact w,h.lifespan w,
    fun _ ht x => (a.inside hd ht x).1,?_,?_,?_,?_,?_,?_⟩
  · intro x
    apply (h.limit.tendsto_at x).fst_nhds.congr'
    filter_upwards [Ico_mem_nhdsLT w.before] with t ht
    exact (a.inside hd ht x).2.eq_of_nhds
  · intro x
    rw [← h.matrix_diverges_iff w hr hk x]
    exact tendsto_congr' ((he x).symm.mono (fun _ ht => congrArg norm ht))
  · intro x hx
    exact ⟨_,(h.regular_matrix w hr hk hx).congr' (he x)⟩
  · exact fun _ hx => a.frontier hd w hs (h.residue w hr hk hx)
  · exact fun _ hx => w.cubic h p hs hx (h.residue w hr hk hx)
  · intro x hx
    have hR := h.full_residue w hr hk hx
    exact ⟨hR.matrix_nonzero,hR.matrix.congr' ((he x).mono fun t ht =>
      congrArg (fun m : Point →L[ℝ] State => (b.stop-t) • m) ht)⟩

theorem forms (ng : NoGap b q) : Forms D₀ b q c Y := by
  obtain ⟨X,f,v,d,e,g₃,h⟩ := w.dynamics p hr hk a hd
  exact ⟨X,f,v,d,e,g₃,h,h.contact.mpr ng⟩

end Until
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end

/-!
## An error bound for the time of first contact

A constant rate λ with absolute error D on the initial slice predicts
the remaining time by μ(a)/λ. The additional error is measured by
the modulus of the first time derivative on the last interval.
-/
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open Top (Cell level μ)
open Sobolev (path)
variable {b : Box} {q : Chart} {Y c D l H t : ℝ} {f v : Cell b → Q}

def RateAtStart (b : Box) (q : Chart) (l D : ℝ) :=
  ∀ x : Cell b, |(values b q [none] b.start x).2.1.1 + l| ≤ D

namespace Until
variable (w : Until b q c Y)
include w

theorem cost_nonneg : 0 ≤ Y := by
  obtain ⟨_,_,_,_,_,A,M,_,_,_,_,_,hc,_,_,hy⟩ := w.pieces b.start ⟨le_rfl,w.before⟩
  exact (Sobolev.factor_nonneg _ hc A M).trans hy

theorem rate_change (x : Cell b) (ht : t ∈ Ico b.start b.stop)
    (hH : b.stop-b.start ≤ H) (hr : RateAtStart b q l D) :
    |(values b q [none] t x).2.1.1 + l| ≤ D + radius c Y H := by
  let d := values b q [none] t x - values b q [none] b.start x
  have hd : |d.2.1.1| ≤ ‖d‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le d.2.1).trans ((norm_fst_le d.2).trans (norm_snd_le d))
  have hm := w.modulus ht (left_mem_Icc.mpr ht.1) (β := [none]) (by decide) x
  have h₀ := w.spacing.speed
  have hy := w.cost_nonneg
  have he : |d.2.1.1| ≤ radius c Y H := (hd.trans hm).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      ((sub_le_sub_right ht.2.le _).trans hH) (by positivity))) (by positivity))
  change |(values b q [none] t x).2.1.1 - (values b q [none] b.start x).2.1.1| ≤ _ at he
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he.1,he.2,(abs_le.mp (hr x)).1,(abs_le.mp (hr x)).2]

theorem predict_label (a : Face b q c Y f v) (hH : b.stop-b.start ≤ H)
    (hr : RateAtStart b q l D) (x : Cell b) :
    |level b q b.start x - (f x).2.1.1 - l*(b.stop-b.start)| ≤
      (D + radius c Y H)*(b.stop-b.start) := by
  have hl : Tendsto (fun t => level b q t x) (𝓝[<] b.stop) (𝓝 (f x).2.1.1) :=
    (a.limit.tendsto_at x).snd_nhds.fst_nhds.fst_nhds
  have ht : Tendsto (fun t => t-b.start) (𝓝[<] b.stop) (𝓝 (b.stop-b.start)) :=
    (show Tendsto id (𝓝[<] b.stop) (𝓝 b.stop) from nhdsWithin_le_nhds).sub_const _
  apply le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.sub hl).sub (ht.const_mul l)).abs) (ht.const_mul (D + radius c Y H))
  filter_upwards [Ioo_mem_nhdsLT w.before] with t hu
  have hd (s) (hs : s ∈ Icc b.start t) :
      HasDerivAt (fun y => level b q y x) (spacingMap (values b q [none] s x)) s :=
    spacingMap.hasFDerivAt.comp_hasDerivAt s (Sobolev.path_deriv
      (w.smooth (show s ∈ Ico b.start b.stop from ⟨hs.1,hs.2.trans_lt hu.2⟩) x) [])
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope _ _ hu.1
    (HasDerivAt.continuousOn hd) (fun _ h => hd _ (Ioo_subset_Icc_self h))
  have he := w.rate_change x (show s ∈ Ico b.start b.stop from ⟨hs.1.le,hs.2.trans hu.2⟩) hH hr
  change |spacingMap (values b q [none] s x) + l| ≤ _ at he
  rw [hs'] at he
  have hh := mul_le_mul_of_nonneg_right he (sub_pos.mpr hu.1).le
  have hh' : |((level b q t x - level b q b.start x) / (t-b.start) + l) * (t-b.start)| ≤
      (D + radius c Y H)*(t-b.start) := by
    rw [abs_mul,abs_of_pos (sub_pos.mpr hu.1)]
    exact hh
  rw [add_mul,div_mul_cancel₀ _ (sub_pos.mpr hu.1).ne'] at hh'
  change |level b q b.start x - level b q t x - l*(t-b.start)| ≤ _
  rw [show level b q b.start x - level b q t x - l*(t-b.start) =
    -(level b q t x - level b q b.start x + l*(t-b.start)) by ring, abs_neg]
  exact hh'

theorem predict (ng : NoGap b q) (hH : b.stop-b.start ≤ H)
    (hr : RateAtStart b q l D) :
    |μ b q b.start - l*(b.stop-b.start)| ≤ (D + radius c Y H)*(b.stop-b.start) := by
  obtain ⟨f,v,a⟩ := w.face
  obtain ⟨x,hx⟩ := (a.contact w).mpr ng
  have hm := w.spacing.minimum b.start ⟨le_rfl,w.before⟩
  obtain ⟨z,hz⟩ := hm.1
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (w.predict_label a hH hr z)).1,a.nonneg z,hz]
  · have h₁ := (abs_le.mp (w.predict_label a hH hr x)).2
    change (f x).2.1.1 = 0 at hx
    have h₂ := hm.2 (show level b q b.start x ∈ range (level b q b.start) from ⟨x,rfl⟩)
    linarith only [h₁,hx,h₂]

end Until
end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
