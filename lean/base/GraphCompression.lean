import LowMatch

/-!
# The same compression in both lower order equations

Differentiate the speed in the label direction and commute the
derivatives of the position. The transverse slope variation then
cancels exactly against the transverse derivative of the spacing in
the transport equation. In the Z equation that derivative remains.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
open Column
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {ν : ℝ} {p : LowTest.Point f}
open TransportFlux

namespace AtPoint
variable (h : AtPoint e t a y b q r φ l U A U₀ S x)
include h

theorem evolution : FromGraph.Evolution e t a y b q r φ x := by
  have hc : FromGraph.Compatible e a y b q r φ x :=
    ⟨h.regular,h.graph,h.ref,h.position,h.chart.plane,
      fun i => (h.chart.spacing i).self_of_nhds,h.chart.state_a,h.chart.state_y,
      h.chart.phi_a,h.chart.phi_y,h.chart.fixed h.graph h.positive.ne',h.chart.normalized⟩
  exact hc.physical_evolution h.chart.physical h.chart.label h.chart.kernel

set_option maxHeartbeats 600000 in
theorem spacing_eq (α : List κ) :
    (b.coeff (q x)).D₀ (dJ (lines e t a y b q r α x)) + (b.coeff (q x)).J * dσ (lines e t a y b q r α x) =
      (b.model (q x)).L ((b.coeff (q x)).R + (b.coeff (q x)).J • (b.coeff (q x)).V) := by
  let J := fun z => (q z).2.1.1
  let σ := fun z => (b.coeff (q z)).σ
  have hc := h.evolution.toCompatible
  have hj : DifferentiableAt ℝ J x := hc.graph_at.snd.fst.fst
  have he := FromGraph.transport_J hc.potential hj hc.speed_at hc.sigma_at
    hc.phi_a h.evolution.phi_t
  have hy (i : ι) : (G ι E (mixed e [y i] (q-r) x)).1 = mixed e [y i] J x := by
    rw [hc.geometry i]
    change _ = fderiv ℝ J x (e (y i))
    rw [show fderiv ℝ J x = _ from hc.graph_at.hasFDerivAt.snd.fst.fst.fderiv]
    rfl
  rw [hc.speed_a] at he
  simp only [hy] at he
  have hJ (d : Dir ι) : dJ (lines e t a y b q r α x) d = mixed e [direction t a y d] J x :=
    (FromGraph.along e (direction t a y d) hj).deriv
  have hd : dσ (lines e t a y b q r α x) = mixed e [a] σ x :=
    (FromGraph.along e a hc.sigma_at).deriv
  simp only [Coeff.D₀,Coeff.along,hJ,hd,direction,smul_eq_mul]
  change mixed e [t] J x + σ x * mixed e [a] J x - _ + _ = _
  change mixed e [t] J x + σ x * mixed e [a] J x =
    _ + _ - (b.coeff (q x)).J * mixed e [a] σ x at he
  rw [he]
  ring

theorem transverse_compression (α : List κ) :
    dy (lines e t a y b q r α x) = (b.model (q x)).L (b.coeff (q x)).R +
      (b.coeff (q x)).J * ((b.model (q x)).L (b.coeff (q x)).V - ∑ i, dd (lines e t a y b q r α x) i) :=
  (h.transport_frame α).compression (L := (b.model (q x)).L) (h.spacing_eq α)

end AtPoint

/-- The multiplier jet uses the absolute coordinates. The curve uses
a displacement from its center. Equality near zero fixes the derivative. -/
theorem shift_rate {u v : ℝ → ℝ} {s d : ℝ} (hu : HasDerivAt u d s)
    (he : ∀ᶠ r in 𝓝 (0 : ℝ), u (r+s) = v r) : d = deriv v 0 := by
  have ht := hu.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).add_const s) (zero_add s).symm
  rw [mul_one] at ht
  exact (ht.congr_of_eventuallyEq (Filter.EventuallyEq.symm he)).deriv.symm

set_option maxHeartbeats 550000 in
theorem LowLink.longitudinal_compression (g : LowLink e t a y b q r S η x ν p)
    (h : AtPoint e t a y b q r φ l U A U₀ S x) (α : List κ) :
    p.j.drift = (b.model (q x)).L (b.coeff (q x)).R +
      (b.coeff (q x)).J * ((b.model (q x)).L (b.coeff (q x)).V - dσ (lines e t a y b q r α x)) +
      ∑ i, (b.coeff (q x)).d i * dJ (lines e t a y b q r α x) (.y i) := by
  have ht : p.j.Jt = dJ (lines e t a y b q r α x) .t :=
    shift_rate p.j.dJt (g.time.mono fun _ hu => hu.1)
  have ha : p.j.Ja = dJ (lines e t a y b q r α x) .a :=
    shift_rate p.j.dJa (g.label.mono fun _ hu => hu.1)
  rw [LowTest.Jet.drift,ht,ha,g.speed]
  have hd := h.spacing_eq α
  simp only [Coeff.D₀,Coeff.along,smul_eq_mul,map_add,map_smul] at hd
  linarith only [hd]

end
end Cusp.StripNorm
