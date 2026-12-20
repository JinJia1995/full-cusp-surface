import ChartData
import ColumnLabel
import ValueRate
import ValuePair
import ColumnCompare

/-!
# The three mixed derivative identities for the graph columns

The slopes Kᵢ and the spacing J are derivatives of the same position
potential, and the Wᵢ are derivatives of the same state potential.
For the reference plane the transverse derivative of J vanishes,
although J itself need not vanish or be constant. The proof removes
only the reference derivatives that occur in these three equations.
-/
namespace Cusp.FromGraph.ChartData

open Filter Frame Normal Chain StripNorm
open scoped ContDiff Topology

variable {ι κ D E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {u v : D → Q ι E} {x : D} {Φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {r : D → E} {A : E → E →L[ℝ] E} {U₀ : E}

section Projections
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A locally zero component has locally zero first derivatives. -/
theorem projection_zero (e : κ → D) (k : κ) (hv : ContDiff ℝ ∞ v)
    (L : Q ι E →L[ℝ] F) (hz : ∀ᶠ z in 𝓝 x, L (v z) = 0) :
    ∀ᶠ z in 𝓝 x, L (mixed e [k] v z) = 0 := by
  have he : L ∘ v =ᶠ[𝓝 x] (0 : Q ι E →L[ℝ] F) ∘ v := hz
  filter_upwards [Germ.mixed_eventuallyEq e [k] he] with z hd
  rw [ValuePair.project e [k] hv L, ValuePair.project e [k] hv (0 : Q ι E →L[ℝ] F)] at hd
  exact hd

/-- Commute the original derivative through the entire word. The only
reference assumption concerns this derivative of the chosen component. -/
theorem commuted_projection (e : κ → D) (α : List κ) (k : κ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (L : Q ι E →L[ℝ] F)
    {g : D → F} (hg : g =ᶠ[𝓝 x] L ∘ u)
    (hz : ∀ᶠ z in 𝓝 x, L (mixed e [k] v z) = 0) :
    L (directional e k (mixed e α (u - v)) x) =
      mixed e α (directional e k g) x := by
  have he : L ∘ directional e k (u - v) =ᶠ[𝓝 x] directional e k g := by
    filter_upwards [Germ.mixed_eventuallyEq e [k] hg, hz] with z hd hzero
    rw [ValuePair.project e [k] hu L] at hd
    change L (mixed e [k] (u - v) z) = mixed e [k] g z
    rw [mixed_sub e [k] hu hv, Pi.sub_apply, map_sub, hzero, sub_zero, hd]
  have hd : ContDiff ℝ ∞ (directional e k (u - v)) := Composition.smooth e [k] (hu.sub hv)
  rw [ValueRate.commute e k α (f := u - v) (hu.sub hv), ← ValuePair.project e α hd L]
  exact (Germ.mixed_eventuallyEq e α he).eq_of_nhds

/-- Two components coming from one potential have symmetric derivatives
after every word, including the empty word. -/
theorem potential_pair (e : κ → D) (α : List κ) (i j : κ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) {P : D → F} (hp : ContDiff ℝ ∞ P)
    (L M : Q ι E →L[ℝ] F)
    (hi : mixed e [i] P =ᶠ[𝓝 x] L ∘ u) (hj : mixed e [j] P =ᶠ[𝓝 x] M ∘ u)
    (hl : ∀ᶠ z in 𝓝 x, L (mixed e [j] v z) = 0)
    (hm : ∀ᶠ z in 𝓝 x, M (mixed e [i] v z) = 0) :
    L (directional e j (mixed e α (u - v)) x) =
      M (directional e i (mixed e α (u - v)) x) := by
  rw [commuted_projection e α j hu hv L hi hl, commuted_projection e α i hu hv M hj hm]
  exact congrArg (fun q => mixed e α q x) (ValueRate.commute e j [i] hp)

end Projections

/-- The ak, mixK and mixW rows of the commuted system. -/
theorem mixed_rows (h : ChartData e t a y b u v Φ l r A U₀ x)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hΦ : ContDiff ℝ ∞ Φ) (α : List κ) :
    (∀ i, (column (directional e a (mixed e α (u - v)) x)).k i =
      (column (directional e (y i) (mixed e α (u - v)) x)).j) ∧
    (∀ i j, (column (directional e (y i) (mixed e α (u - v)) x)).k j =
      (column (directional e (y j) (mixed e α (u - v)) x)).k i) ∧
    ∀ i j, (column (directional e (y i) (mixed e α (u - v)) x)).w j =
      (column (directional e (y j) (mixed e α (u - v)) x)).w i := by
  let J := (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp (G ι E)
  let K (i : ι) : Q ι E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E))
  let W (i : ι) : Q ι E →L[ℝ] E :=
    (ContinuousLinearMap.proj i : (ι → E) →L[ℝ] E).comp
      ((ContinuousLinearMap.snd ℝ E (ι → E)).comp (H ι E))
  have hk (i : ι) (k : κ) : ∀ᶠ z in 𝓝 x, K i (mixed e [k] v z) = 0 :=
    projection_zero e k hv (K i) (h.plane.mono fun _ hz => congrFun hz.2 i)
  have hw (i : ι) (k : κ) : ∀ᶠ z in 𝓝 x, W i (mixed e [k] v z) = 0 :=
    projection_zero e k hv (W i) (h.plane.mono fun _ hz => congrFun (congrArg Prod.snd hz.1) i)
  exact ⟨fun i => potential_pair e α (y i) a hu hv hΦ (K i) J
      (h.phi_y i) h.phi_a (hk i a) (h.spacing i),
    fun i j => potential_pair e α (y j) (y i) hu hv hΦ (K j) (K i)
      (h.phi_y j) (h.phi_y i) (hk j (y i)) (hk i (y j)),
    fun i j => potential_pair e α (y j) (y i) hu hv hu.fst (W j) (W i)
      (h.state_y j) (h.state_y i) (hw j (y i)) (hw i (y j))⟩

end Cusp.FromGraph.ChartData
