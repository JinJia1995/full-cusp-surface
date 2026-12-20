import LabelRow
import ValueRate

/-!
# The spacing equation for the plane reference

The reference spacing need not be positive. Since K, V and W vanish
locally, the position equation reduces to the characteristic speed.
Its label derivative gives the time derivative of the reference spacing.
-/
namespace Cusp.StripNorm.Frozen
open Filter Frame Normal Column Chain FromGraph
open scoped ContDiff Topology

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

/-- The chart already supplies the vanishing of K, V, W and ∂ᵢJ.
Here we specify the potential and the state derivative of the plane wave. -/
structure LabelReference (e : κ → D) (t a : κ) (b : Symbols ι E)
    (r : D → Q ι E) (ψ : D → ℝ) (x : D) : Prop where
  eq : ValueRate.Equations e t b r ψ x
  smooth : ContDiff ℝ ∞ ψ
  phi_a : mixed e [a] ψ =ᶠ[𝓝 x] fun z => (r z).2.1.1
  state_a : mixed e [a] (fun z => (r z).1) =ᶠ[𝓝 x] fun z => (b.coeff (r z)).R

theorem label_sigma_plane (b : Symbols ι E) {z : Q ι E} (hz : H ι E z = 0) :
    (b.coeff z).σ = 0 := by
  have he : z.2.2 = 0 := hz
  simp [Symbols.coeff_σ, he]

theorem labelForcing_plane (b : Symbols ι E) {z : Q ι E} (hz : H ι E z = 0) :
    labelForcing b z = (b.model z).L (b.coeff z).R := by
  have hv : (b.coeff z).V = 0 := congrArg Prod.fst hz
  have hw : (b.model z).W = 0 := congrArg Prod.snd hz
  simp [labelForcing, sigmaU, hv, hw]

theorem labelPrincipal_plane (b : Symbols ι E) (t a : κ) (y : ι → κ) (w : Site κ ι E)
    (hz : H ι E w.1 = 0) (hh : H ι E (w.2 a) = 0) (hk : (G ι E (w.2 a)).2 = 0)
    (hj : ∀ i, (G ι E (w.2 (y i))).1 = 0) :
    labelPrincipal b t a y w = (G ι E (w.2 t)).1 := by
  have hH : (w.2 a).2.2 = 0 := hh
  have hK : (w.2 a).2.1.2 = 0 := hk
  have hJ (i) : (w.2 (y i)).2.1.1 = 0 := hj i
  simp [labelPrincipal, rowError, Coeff.D₀, Coeff.along, Coeff.s, slopes, column,
    direction, label_sigma_plane b hz, hH, hK, hJ, G_apply]

theorem label_plane_time (hr : ContDiff ℝ ∞ r) (hb : b.RegularAt (r x))
    (hp : ∀ᶠ z in 𝓝 x, H ι E (r z) = 0)
    (hk : (G ι E (mixed e [a] r x)).2 = 0)
    (hψ : ContDiff ℝ ∞ ψ)
    (ha : mixed e [a] ψ =ᶠ[𝓝 x] fun z => (r z).2.1.1)
    (ht : mixed e [t] ψ =ᶠ[𝓝 x]
      fun z => b.Λ (Symbols.uk (r z)) - (r z).2.1.1 * (b.coeff (r z)).σ)
    (hu : mixed e [a] (fun z => (r z).1) x = (b.coeff (r x)).R) :
    (G ι E (mixed e [t] r x)).1 = (b.model (r x)).L (b.coeff (r x)).R := by
  have hΛ : mixed e [t] ψ =ᶠ[𝓝 x] b.Λ ∘ Symbols.uk ∘ r := by
    filter_upwards [ht, hp] with z hz hv
    rw [hz, label_sigma_plane b hv, mul_zero, sub_zero]
    rfl
  have hd := ((contDiff_infty_iff_fderiv.mp hr).1 x).hasFDerivAt
  have hΛ' := (hb.Λ.differentiableAt (by simp)).hasFDerivAt.comp x
    (hd.fst.prodMk hd.snd.fst.snd)
  have he := cross_derivatives hψ ha hΛ hd.snd.fst.fst hΛ'
  change (G ι E (mixed e [t] r x)).1 = fderiv ℝ b.Λ (Symbols.uk (r x))
    ((mixed e [a] r x).1, (G ι E (mixed e [a] r x)).2) at he
  change fderiv ℝ (fun z => (r z).1) x (e a) = _ at hu
  rw [hd.fst.fderiv] at hu
  change (mixed e [a] r x).1 = _ at hu
  rw [he, hu, hk, Symbols.model_L]

theorem label_reference_germ (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hr : ∀ᶠ z in 𝓝 x, b.RegularAt (r z)) (hψ : LabelReference e t a b r ψ x) :
    ∀ᶠ z in 𝓝 x, labelForcing b (r z) = labelPrincipal b t a y (site e r z) := by
  let K := (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E)
  filter_upwards [h.chart.plane.eventually_nhds, eventually_all.mpr h.chart.spacing, hr,
    hψ.phi_a.eventuallyEq_nhds, hψ.eq.phi_t.eventuallyEq_nhds, hψ.state_a]
    with z hp hj hb ha ht hu
  have hh : H ι E (mixed e [a] r z) = 0 :=
    (ChartData.projection_zero e a h.ref (H ι E) (hp.mono fun _ hz => hz.1)).self_of_nhds
  have hk : (G ι E (mixed e [a] r z)).2 = 0 :=
    (ChartData.projection_zero e a h.ref K (hp.mono fun _ hz => hz.2)).self_of_nhds
  have hz := hp.self_of_nhds.1
  rw [labelForcing_plane b hz, labelPrincipal_plane b t a y (site e r z) hz hh hk hj]
  exact (label_plane_time h.ref hb (hp.mono fun _ h0 => h0.1) hk hψ.smooth ha ht hu).symm

end Cusp.StripNorm.Frozen
