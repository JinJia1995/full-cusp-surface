import FrozenCompat

/-!
# The transverse state equation on the physical graph

Differentiate the value equation in direction i and use Wᵢ = ∂ᵢU.
Commuting the label derivative with ∂ᵢ puts the drift on Wᵢ. The
symmetries of the two transverse Hessians then put the first derivatives
of W and K in the order used by the principal row.
-/

namespace Cusp.StripNorm.Frozen
open Frame Normal Column Chain
open scoped ContDiff
noncomputable section

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Symbols ι E}

/-- The part of the flux and drift variations coming from ∂ᵢU. -/
def waveForcing (b : Symbols ι E) (z : Q ι E) (i : ι) : E :=
  let c := b.coeff z
  let m := b.model z
  (-(m.MU (m.W i) c.V) - (∑ j, m.DU j (m.W i) (m.W j)) -
    sigmaU c m (m.W i) • (c.R + c.J • c.V))

theorem wave_smooth {z : Q ι E} (h : b.RegularAt z) :
    ContDiffAt ℝ ∞ (waveForcing b) z := by
  have hs := h.smooth
  apply contDiffAt_pi.mpr
  intro i
  unfold waveForcing
  refine ((((hs.MU.clm_apply (hs.W i)).clm_apply hs.V).neg.sub ?_).sub
    ((hs.sigmaU i).smul (hs.R.add (hs.J.smul hs.V))))
  exact ContDiffAt.sum fun j _ => ((hs.DU j).clm_apply (hs.W i)).clm_apply (hs.W j)

theorem wave_plane (b : Symbols ι E) {z : Q ι E} (hz : H ι E z = 0) :
    waveForcing b z = 0 := by
  have hw : (b.model z).W = 0 := congrArg Prod.snd hz
  funext i
  simp [waveForcing, sigmaU, hw]

omit [DecidableEq ι] in
theorem wave_parts (c : Coeff ι E) (m : Model ι E) (v : Dir ι → Data ι E) (i : ι)
    (h : c.along (fun d => (v d).w i) =
      -(((m.MU (m.W i) - ∑ j, (v (.y j)).k i • c.C j) c.V +
        c.M (v (.y i)).v) +
        ∑ j, (m.DU j (m.W i) (m.W j) + c.D j ((v (.y j)).w i))) -
      (sigmaU c m (m.W i) + c.s (v (.y i))) • (c.R + c.J • c.V)) :
    -(m.MU (m.W i) c.V) - (∑ j, m.DU j (m.W i) (m.W j)) -
      sigmaU c m (m.W i) • (c.R + c.J • c.V) = (rowError c v).w i := by
  simp only [rowError, h, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, Finset.sum_add_distrib, add_smul]
  abel

variable {S : Q ι E → LocalEnergy.Form E}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

/-- The term σ ∂ᵢF from differentiating σ F is precisely σ ∂ₐWᵢ. -/
theorem wave_transport (h : AtPoint e t a y b q r φ l U A U₀ S x) (i : ι) :
    (H ι E (mixed e [t] q x)).2 i + (b.coeff (q x)).σ • (H ι E (mixed e [a] q x)).2 i =
      -mixed e [y i] (FromGraph.Compatible.flux b ∘ q) x -
      mixed e [y i] (fun z => (b.coeff (q z)).σ) x • FromGraph.longitudinal b (q x) := by
  have hc := h.evolution.toCompatible
  have hw := hasFDerivAt_pi'.mp hc.graph_at.hasFDerivAt.snd.snd.snd i
  have hf := hc.longitudinal_at.hasFDerivAt
  have ht := hc.flux_at.hasFDerivAt.neg.sub (hc.sigma_at.hasFDerivAt.smul hf)
  have he := FromGraph.cross_derivatives hc.graph.fst (hc.state_y i) h.evolution.state_t hw ht
  have ha := FromGraph.cross_derivatives hc.graph.fst (hc.state_y i) hc.state_a hw hf
  change (H ι E (mixed e [t] q x)).2 i =
    -mixed e [y i] (FromGraph.Compatible.flux b ∘ q) x -
    ((b.coeff (q x)).σ • mixed e [y i] (FromGraph.longitudinal b ∘ q) x +
      mixed e [y i] (fun z => (b.coeff (q z)).σ) x • FromGraph.longitudinal b (q x)) at he
  change (H ι E (mixed e [a] q x)).2 i =
    mixed e [y i] (FromGraph.longitudinal b ∘ q) x at ha
  rw [he, ha]
  abel

theorem wave_eq (h : AtPoint e t a y b q r φ l U A U₀ S x) (i : ι) :
    waveForcing b (q x) i = (rowError (b.coeff (q x)) (slopes t a y (site e q x))).w i := by
  have hc := h.evolution.toCompatible
  have he := wave_transport h i
  have hg : mixed e [y i] (FromGraph.Compatible.flux b ∘ q) x =
      fderiv ℝ (FromGraph.Compatible.flux b) (q x) (mixed e [y i] q x) :=
    DFunLike.congr_fun (fderiv_comp x
      ((FromGraph.Compatible.flux_smooth h.regular).differentiableAt (by simp))
      hc.graph_at) (e (y i))
  have hk := hc.symmetric_slopes i
  have hw := hc.symmetric_states i
  simp only [hc.geometry] at hk
  simp only [hc.state] at hw
  rw [hg, FromGraph.Compatible.flux_derivative h.regular h.evolution.shifted,
    sigma_split h (y i), hc.transverse i] at he
  simp only [hk, hw] at he
  exact wave_parts (b.coeff (q x)) (b.model (q x)) (slopes t a y (site e q x)) i he

end
end Cusp.StripNorm.Frozen
