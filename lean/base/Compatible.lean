import Coefficients
import Jets

/-!
# Compatibility from the graph potentials

The graph stores U, J, K, V and W. Its two potentials are U and Φ.
The relation Wᵢ = ∂ᵢU gives ∂ₐWᵢ by differentiating the equation for
∂ₐU. The same argument for Φ yields ∂ₐKᵢ = ∂ᵢJ and ∂ᵢKⱼ = ∂ⱼKᵢ.
All three calculations use only identities on a neighborhood of the
point, so they remain valid after a smooth extension outside the chart.
-/

namespace Cusp.FromGraph

open Filter Frame Normal
open scoped ContDiff Topology
noncomputable section

variable {κ ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If p and q locally represent two directional derivatives of f, the
corresponding derivatives of p and q agree in the opposite directions.
The value space may be scalar or vector valued. -/
theorem cross_derivatives {e : κ → D} {i j : κ} {f p q : D → E} {x : D}
    {P Q : D →L[ℝ] E} (hf : ContDiff ℝ ∞ f)
    (hi : Chain.mixed e [i] f =ᶠ[𝓝 x] p) (hj : Chain.mixed e [j] f =ᶠ[𝓝 x] q)
    (hp : HasFDerivAt p P x) (hq : HasFDerivAt q Q x) :
    P (e j) = Q (e i) := by
  obtain ⟨h₁, hd⟩ := contDiff_infty_iff_fderiv.mp hf
  have h₂ := (contDiff_infty_iff_fderiv.mp hd).1
  rw [← hp.fderiv, ← hq.fderiv, ← hi.fderiv_eq, ← hj.fderiv_eq]
  change fderiv ℝ (fun z => fderiv ℝ f z (e i)) x (e j) =
    fderiv ℝ (fun z => fderiv ℝ f z (e j)) x (e i)
  rw [fderiv_clm_apply (h₂ x) (differentiableAt_const (e i)),
    fderiv_clm_apply (h₂ x) (differentiableAt_const (e j))]
  simpa using second_derivative_symmetric (fun z => (h₁ z).hasFDerivAt)
    (h₂ x).hasFDerivAt (e j) (e i)

variable [Fintype ι]

/-- The sole evolution row still required for the unprojected normal
system. In particular this proposition imposes no condition on Wₐ. -/
def VRow (c : Column.Coeff ι E) (q : Model ι E) (x : Jet ι E) : Prop :=
  c.J • (x.t.1 + c.σ • x.a.1) + c.M x.a.1 +
    c.J • (∑ i, c.D i (x.y i).1) + (∑ i, c.C i (slope c (x.g i).2)) +
    x.σa • c.R - c.J • (∑ i, x.σy i • c.Ri i) = sourceV c q


/-- Split the actual derivative of R into its state part and the sum
of its slope derivatives in the coordinate directions. -/
theorem polarization_split [DecidableEq ι] (s : Symbols ι E) (z : Q ι E) (w : E) (k : ι → ℝ) :
    fderiv ℝ s.R (Symbols.uk z) (w, k) =
      (s.model z).RU w + slope (s.coeff z) k := by
  have he : (w, k) = (w, (0 : ι → ℝ)) + ∑ i, k i • Symbols.slopeDirection E i := by
    apply Prod.ext
    · simp [Prod.fst_sum, Symbols.slopeDirection]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Symbols.slopeDirection, zero_add]
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · simp
  rw [he, map_add, map_sum]
  simp only [map_smul]
  rfl

/-- The reference state H and slopes K vanish locally. Its spacing can
vary in time and in the label. The only condition on that spacing is a
vanishing transverse derivative at the evaluation point. -/
structure Compatible (e : κ → D) (a : κ) (y : ι → κ) (s : Symbols ι E)
    (u v : D → Q ι E) (Φ : D → ℝ) (x : D) : Prop where
  regular : s.RegularAt (u x)
  graph : ContDiff ℝ ∞ u
  reference : ContDiff ℝ ∞ v
  potential : ContDiff ℝ ∞ Φ
  plane : ∀ᶠ z in 𝓝 x, H ι E (v z) = 0 ∧ (G ι E (v z)).2 = 0
  spacing : ∀ i, (G ι E (Chain.mixed e [y i] v x)).1 = 0
  state_a : Chain.mixed e [a] (fun z => (u z).1) =ᶠ[𝓝 x]
    fun z => s.R (Symbols.uk (u z)) + (u z).2.1.1 • (u z).2.2.1
  state_y : ∀ i, Chain.mixed e [y i] (fun z => (u z).1) =ᶠ[𝓝 x]
    fun z => (u z).2.2.2 i
  phi_a : Chain.mixed e [a] Φ =ᶠ[𝓝 x] fun z => (u z).2.1.1
  phi_y : ∀ i, Chain.mixed e [y i] Φ =ᶠ[𝓝 x] fun z => (u z).2.1.2 i
  fixed : ∀ᶠ z in 𝓝 x, s.ℓ (u z).2.2.1 = 0
  normalized : ∀ᶠ p in 𝓝 (Symbols.uk (u x)), s.ℓ (s.R p) = 1

namespace Compatible

variable {e : κ → D} {a : κ} {y : ι → κ} {s : Symbols ι E}
  {u v : D → Q ι E} {Φ : D → ℝ} {x : D} (h : Compatible e a y s u v Φ x)

include h

theorem graph_at : DifferentiableAt ℝ u x :=
  (contDiff_infty_iff_fderiv.mp h.graph).1 x

theorem reference_at : DifferentiableAt ℝ v x :=
  (contDiff_infty_iff_fderiv.mp h.reference).1 x

theorem unit [DecidableEq ι] : (s.coeff (u x)).ℓ (s.coeff (u x)).R = 1 := h.normalized.self_of_nhds

theorem transverse (i : ι) :
    (Chain.mixed e [y i] u x).1 = (H ι E (u x)).2 i := by
  have he := (h.state_y i).self_of_nhds
  change fderiv ℝ (fun z => (u z).1) x (e (y i)) = _ at he
  rw [h.graph_at.hasFDerivAt.fst.fderiv] at he
  exact he

theorem state (k : κ) :
    H ι E (Chain.mixed e [k] (u - v) x) = H ι E (Chain.mixed e [k] u x) :=
  projected e k (H ι E) h.graph_at h.reference_at (h.plane.mono fun _ hz => hz.1)

theorem geometry (i : ι) :
    G ι E (Chain.mixed e [y i] (u - v) x) = G ι E (Chain.mixed e [y i] u x) := by
  apply Prod.ext
  · rw [Chain.mixed_sub e _ h.graph h.reference, Pi.sub_apply, map_sub, Prod.fst_sub,
      h.spacing, sub_zero]
  · exact projected e (y i) ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E))
      h.graph_at h.reference_at (h.plane.mono fun _ hz => hz.2)

/-- Differentiating the fixed label constraint gives both the time
and the label restrictions in the normal system. -/
theorem fixed_deriv [DecidableEq ι] (k : κ) :
    (s.coeff (u x)).ℓ (H ι E (Chain.mixed e [k] (u - v) x)).1 = 0 := by
  rw [h.state]
  have he : s.ℓ ∘ (fun z => (u z).2.2.1) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := h.fixed
  have hd := s.ℓ.hasFDerivAt.comp x h.graph_at.hasFDerivAt.snd.snd.fst
  have hz := (hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (0 : ℝ) x)
  exact DFunLike.congr_fun hz (e k)

/-- Equality of the two mixed derivatives of the position potential
replaces the label derivative of K by the transverse derivative of J. -/
theorem label_slope (i : ι) :
    (G ι E (Chain.mixed e [a] (u - v) x)).2 i =
      (G ι E (Chain.mixed e [y i] (u - v) x)).1 := by
  have hk := projected e a ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E))
    h.graph_at h.reference_at (h.plane.mono fun _ hz => hz.2)
  change (G ι E (Chain.mixed e [a] (u - v) x)).2 =
    (G ι E (Chain.mixed e [a] u x)).2 at hk
  rw [hk, h.geometry]
  have hu := h.graph_at.hasFDerivAt.snd.fst
  exact cross_derivatives h.potential (h.phi_y i) h.phi_a (hasFDerivAt_pi'.mp hu.snd i) hu.fst

theorem symmetric_slopes (i j : ι) :
    (G ι E (Chain.mixed e [y i] (u - v) x)).2 j =
      (G ι E (Chain.mixed e [y j] (u - v) x)).2 i := by
  rw [h.geometry, h.geometry]
  have hk := hasFDerivAt_pi'.mp h.graph_at.hasFDerivAt.snd.fst.snd
  exact cross_derivatives h.potential (h.phi_y j) (h.phi_y i) (hk j) (hk i)

theorem symmetric_states (i j : ι) :
    (H ι E (Chain.mixed e [y i] (u - v) x)).2 j =
      (H ι E (Chain.mixed e [y j] (u - v) x)).2 i := by
  rw [h.state, h.state]
  have hw := hasFDerivAt_pi'.mp h.graph_at.hasFDerivAt.snd.snd.snd
  exact cross_derivatives h.graph.fst (h.state_y j) (h.state_y i) (hw j) (hw i)

/-- Compute Wᵢₐ from the state potential. The product rule contributes
J ∂ᵢV and (∂ᵢJ) V, while the derivative of R contributes both R_U Wᵢ
and the slope sum. No division by J occurs. -/
theorem compat [DecidableEq ι] (i : ι) :
    (H ι E (Chain.mixed e [a] (u - v) x)).2 i =
      (s.coeff (u x)).J • (H ι E (Chain.mixed e [y i] (u - v) x)).1 +
      slope (s.coeff (u x)) (G ι E (Chain.mixed e [y i] (u - v) x)).2 +
      (G ι E (Chain.mixed e [y i] (u - v) x)).1 • (s.coeff (u x)).V +
      (s.model (u x)).RU ((s.model (u x)).W i) := by
  rw [h.state, h.state, h.geometry]
  have hu := h.graph_at.hasFDerivAt
  have hr := (h.regular.R.differentiableAt (by simp)).hasFDerivAt.comp x
    (hu.fst.prodMk hu.snd.fst.snd)
  have hf := hr.add (hu.snd.fst.fst.smul hu.snd.snd.fst)
  have hw := hasFDerivAt_pi'.mp hu.snd.snd.snd i
  have he := cross_derivatives h.graph.fst (h.state_y i) h.state_a hw hf
  change (H ι E (Chain.mixed e [a] u x)).2 i =
    fderiv ℝ s.R (Symbols.uk (u x))
      ((Chain.mixed e [y i] u x).1, (G ι E (Chain.mixed e [y i] u x)).2) +
    ((s.coeff (u x)).J • (H ι E (Chain.mixed e [y i] u x)).1 +
      (G ι E (Chain.mixed e [y i] u x)).1 • (s.coeff (u x)).V) at he
  rw [he, polarization_split, h.transverse]
  change _ = _ + (s.model (u x)).RU ((H ι E (u x)).2 i)
  abel

/-- Assemble the raw normal system from potential identities, the
normalization of R and the unprojected V evolution row. -/
theorem raw [DecidableEq ι] (t : κ)
    (hv : VRow (s.coeff (u x)) (s.model (u x))
      (jet e t a y (fun z => (s.coeff (u z)).σ) u v x)) :
    Raw (s.coeff (u x)) (s.model (u x))
      (jet e t a y (fun z => (s.coeff (u z)).σ) u v x) :=
  ⟨h.regular.label_Ri h.normalized, h.fixed_deriv t, h.fixed_deriv a, hv, h.compat⟩

end Compatible
end
end Cusp.FromGraph
