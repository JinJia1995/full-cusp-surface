import Compatible
import SymbolJets

/-!
# Label derivative of the graph flux

The flux G is the sum of M V and the transverse terms Dᵢ Wᵢ.
Its derivative has a coefficient part and a state part for every summand.
In the label direction the state potential gives Uₐ = R + J V, while
the position potential replaces Kᵢₐ by the transverse derivative of J.
-/
namespace Cusp.FromGraph.Compatible
open Frame Normal
open scoped ContDiff
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι]

def flux (s : Symbols ι E) (z : Q ι E) : E :=
  (s.coeff z).M (s.coeff z).V + ∑ i, (s.coeff z).D i ((s.model z).W i)

variable {s : Symbols ι E} {z : Q ι E}

theorem flux_smooth (h : s.RegularAt z) : ContDiffAt ℝ ∞ (flux s) z := by
  have hc := h.smooth
  unfold flux
  exact (hc.M.clm_apply hc.V).add
    (ContDiffAt.sum fun i _ => (hc.D i).clm_apply (hc.W i))

/-- The differential on the full space Q, before inserting a solution. -/
theorem flux_derivative (h : s.RegularAt z) (hM : s.ShiftedAt z) (w : Q ι E) :
    fderiv ℝ (flux s) z w =
      ((s.model z).MU w.1 - ∑ i, (G ι E w).2 i • (s.coeff z).C i) (s.coeff z).V +
      (s.coeff z).M (H ι E w).1 +
      ∑ i, ((s.model z).DU i w.1 ((s.model z).W i) + (s.coeff z).D i ((H ι E w).2 i)) := by
  have hu := (hasFDerivAt_id (𝕜 := ℝ) z).snd.snd
  have mv := (h.smooth.M.differentiableAt (by simp)).hasFDerivAt.clm_apply hu.fst
  have dw (i : ι) := ((h.smooth.D i).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_pi'.mp hu.snd i)
  have hd := (mv.add (HasFDerivAt.sum (u := Finset.univ) (fun i _ => dw i))).fderiv
  change fderiv ℝ (flux s) z = _ at hd
  rw [hd, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl ?_)
  · change (s.coeff z).M (H ι E w).1 +
      fderiv ℝ (fun p => (s.coeff p).M) z w (s.coeff z).V = _
    rw [h.matrix_rule hM, add_comm]
  · intro i _
    change (s.coeff z).D i ((H ι E w).2 i) +
      fderiv ℝ (fun p => (s.coeff p).D i) z w ((s.model z).W i) = _
    rw [h.transport_rule, add_comm]

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {a : κ} {y : ι → κ} {u v : D → Q ι E} {Φ : D → ℝ} {x : D}
  (h : Compatible e a y s u v Φ x)

include h

theorem flux_at : DifferentiableAt ℝ (flux s ∘ u) x :=
  ((flux_smooth h.regular).differentiableAt (by simp)).comp x h.graph_at

/-- The speed σ is the negative fixed label functional applied to G. -/
theorem sigma_at : DifferentiableAt ℝ (fun z => (s.coeff (u z)).σ) x :=
  (s.ℓ.differentiableAt.comp x h.flux_at).neg

theorem normal_state :
    (Chain.mixed e [a] u x).1 = (s.coeff (u x)).R + (s.coeff (u x)).J • (s.coeff (u x)).V := by
  have he := h.state_a.self_of_nhds
  change fderiv ℝ (fun z => (u z).1) x (e a) = _ at he
  rw [h.graph_at.hasFDerivAt.fst.fderiv] at he
  exact he

omit [DecidableEq ι] in
theorem normal_slope (i : ι) :
    (G ι E (Chain.mixed e [a] u x)).2 i =
      (G ι E (Chain.mixed e [y i] (u - v) x)).1 := by
  have hk := projected e a ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E))
    h.graph_at h.reference_at (h.plane.mono fun _ hz => hz.2)
  change (G ι E (Chain.mixed e [a] (u - v) x)).2 =
    (G ι E (Chain.mixed e [a] u x)).2 at hk
  rw [← hk, h.label_slope i]

/-- Substitute the potential identities into the actual mixed derivative.
The label derivative of W is left in the jet for the compatibility row. -/
theorem label_G (hM : s.ShiftedAt (u x)) (t : κ) :
    let c := s.coeff (u x)
    let q := s.model (u x)
    let b := jet e t a y (fun z => (s.coeff (u z)).σ) u v x
    Chain.mixed e [a] (flux s ∘ u) x =
      (q.MU (c.R + c.J • c.V) - ∑ i, (b.g i).1 • c.C i) c.V + c.M b.a.1 +
      ∑ i, (q.DU i (c.R + c.J • c.V) (q.W i) + c.D i (b.a.2 i)) := by
  have he : Chain.mixed e [a] (flux s ∘ u) x =
      fderiv ℝ (flux s) (u x) (Chain.mixed e [a] u x) :=
    DFunLike.congr_fun (fderiv_comp x
      ((flux_smooth h.regular).differentiableAt (by simp)) h.graph_at) (e a)
  dsimp only [jet]
  rw [he, flux_derivative h.regular hM, h.normal_state, ← h.state a]
  simp only [h.normal_slope]

end
end Cusp.FromGraph.Compatible
