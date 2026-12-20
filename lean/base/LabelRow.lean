import RawGerm
import RawEntries

/-!
# The transport equation for the spacing

Differentiate the position equation in the label direction. The derivative
of the characteristic speed with respect to K yields the transverse drift.
Only the variation of σ in the state U belongs to the forcing. Its variation
in K, V and W gives the scalar s in the principal row.
-/

namespace Cusp.StripNorm.Frozen
open Filter Frame Normal Column Chain FromGraph
open scoped ContDiff Topology
noncomputable section

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

def labelForcing (b : Symbols ι E) (z : Q ι E) : ℝ :=
  let c := b.coeff z
  let m := b.model z
  let F := c.R + c.J • c.V
  m.L F - c.J * sigmaU c m F

def labelPrincipal (b : Symbols ι E) (t a : κ) (y : ι → κ) (w : Site κ ι E) : ℝ :=
  (rowError (b.coeff w.1) (slopes t a y w)).j

theorem labelForcing_smooth {z : Q ι E} (hb : b.RegularAt z) :
    ContDiffAt ℝ ∞ (labelForcing b) z := by
  have h := hb.smooth
  have hF := h.R.add (h.J.smul h.V)
  have ha : ContDiffAt ℝ ∞ (fun z => sigmaU (b.coeff z) (b.model z)
      ((b.coeff z).R + (b.coeff z).J • (b.coeff z).V)) z := by
    unfold sigmaU
    refine (h.ℓ.clm_apply (((h.MU.clm_apply hF).clm_apply h.V).add ?_)).neg
    exact ContDiffAt.sum fun i _ => ((h.DU i).clm_apply hF).clm_apply (h.W i)
  exact (h.L.clm_apply hF).sub (h.J.mul ha)

theorem labelPrincipal_smooth [Fintype κ] {w : Site κ ι E}
    (hb : b.RegularAt w.1) (t a : κ) (y : ι → κ) :
    ContDiffAt ℝ ∞ (labelPrincipal b t a y) w := by
  have h := lift_smooth hb
  have hj (d) := (slopes_smooth t a y w d).snd.fst.fst
  unfold labelPrincipal rowError Coeff.D₀ Coeff.along
  dsimp only
  exact (((hj .t).add (h.σ.smul (hj .a))).sub
    (ContDiffAt.sum fun i _ => (h.d i).smul (hj (.y i)))).add
      (h.J.mul (scalar_smooth hb t a y .a))

theorem label_at_solution (h : AtPoint e t a y b q r φ l U A U₀ S x) :
    labelForcing b (q x) = labelPrincipal b t a y (site e q x) := by
  have hc := h.evolution.toCompatible
  let J := fun z => (q z).2.1.1
  have hd := hc.graph_at.hasFDerivAt.snd.fst.fst
  have hj (k : κ) : mixed e [k] J x = (G ι E (mixed e [k] q x)).1 :=
    DFunLike.congr_fun hd.fderiv (e k)
  have he := transport_J (J := J) hc.potential hd.differentiableAt
    hc.speed_at hc.sigma_at hc.phi_a h.evolution.phi_t
  rw [hj t, hj a, hc.speed_a, sigma_split h a, hc.normal_state] at he
  simp only [hc.geometry] at he
  exact separate_slope he

theorem label_solution_germ (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hs : ∀ᶠ z in 𝓝 x, b.RegularAt (q z)) :
    ∀ᶠ z in 𝓝 x, labelForcing b (q z) = labelPrincipal b t a y (site e q z) := by
  have hk : ContinuousAt (fun z => Symbols.uk (q z)) x :=
    h.graph.continuous.continuousAt.fst.prodMk h.graph.continuous.continuousAt.snd.fst.snd
  have hj : ∀ᶠ z in 𝓝 x, 0 < (q z).2.1.1 :=
    (isOpen_lt continuous_const h.graph.continuous.snd.fst.fst).mem_nhds h.positive
  filter_upwards [chart_germ h, hs, hj, hk.eventually h.kernel.eventually_nhds]
    with z hc hz hp hn
  have h0 : AtPoint e t a y b q r φ l U A U₀ (fun _ => 0) z :=
    ⟨hc, h.graph, h.ref, h.position, hz, hp, hn,
      differentiableAt_const (𝕜 := ℝ) (x := q z) (0 : LocalEnergy.Form E),
      fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  exact label_at_solution h0

end
end Cusp.StripNorm.Frozen
