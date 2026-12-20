import FrozenRows
import JointEnergy

/-!
# Continuity of the geometric rate on a fixed slice

A line derivative is the Fréchet derivative of the ambient function
evaluated on a fixed vector. This representation gives continuity
after composition with the slice map. For the geometric density the
only norm requiring differentiation is the squared state norm.
-/

namespace Cusp.StripNorm
open Frame Chain Geometric MeasureTheory Set
open scoped ContDiff

variable {D Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω]

theorem line_deriv_continuous (v : D) {X : Ω → D} {f : D → ℝ}
    (hX : Continuous X) (hf : ∀ z, ContDiffAt ℝ 1 f (X z)) :
    Continuous (fun z => deriv (f ∘ FromGraph.line (X z) v) 0) := by
  have he : (fun z => deriv (f ∘ FromGraph.line (X z) v) 0) =
      fun z => fderiv ℝ f (X z) v := by
    funext z
    exact (((hf z).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (FromGraph.line_deriv (X z) v) (FromGraph.line_zero (X z) v).symm).deriv
  rw [he]
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hd : ContinuousAt (fun x => fderiv ℝ f x v) (X z) :=
    (((hf z).fderiv_right (m := 0) (by simp)).clm_apply (contDiffAt_const (c := v))).continuousAt
  exact hd.comp (x := z) hX.continuousAt

variable {κ ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q r : D → Q ι E} {φ ψ η : D → ℝ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E}

/-- The geometric density involves no division by the spacing. -/
theorem baseSquare_smooth (e : κ → D) (α : List κ) {x : D}
    (hq : ContDiff ℝ ∞ q) (hu : ContDiff ℝ ∞ (q-r)) (hf : ContDiff ℝ ∞ (φ-ψ))
    (hb : b.RegularAt (q x)) (hS : ContDiffAt ℝ 1 S (q x))
    (hNorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2)) :
    ContDiffAt ℝ 1 (baseSquare e q r φ ψ b S α) x := by
  let c := fun z => b.coeff (q z)
  let u := mixed e α (q-r)
  have hw : ContDiffAt ℝ 1 u x := (Composition.smooth e α hu).contDiffAt.of_le (by simp)
  have hp : ContDiffAt ℝ 1 (mixed e α (φ-ψ)) x :=
    (Composition.smooth e α hf).contDiffAt.of_le (by simp)
  have hA : ContDiffAt ℝ 1 (fun z => S (q z)) x := hS.comp x (hq.contDiffAt.of_le (by simp))
  have hc := hb.smooth
  have hj : ContDiffAt ℝ 1 (fun z => (c z).J) x :=
    (hc.J.comp x hq.contDiffAt).of_le (by simp)
  have hR : ContDiffAt ℝ 1 (fun z => (c z).R) x :=
    (hc.R.comp x hq.contDiffAt).of_le (by simp)
  have hV : ContDiffAt ℝ 1 (fun z => (c z).V) x :=
    (hc.V.comp x hq.contDiffAt).of_le (by simp)
  have hRi (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).Ri i) x :=
    ((hc.Ri i).comp x hq.contDiffAt).of_le (by simp)
  have hk (i : ι) : ContDiffAt ℝ 1 (fun z => (column (u z)).k i) x :=
    contDiffAt_pi.mp hw.snd.fst.snd i
  have hy (i : ι) : ContDiffAt ℝ 1 (fun z => (c z).Y (column (u z)) i) x :=
    (contDiffAt_pi.mp hw.snd.snd.snd i).sub ((hk i).smul hV)
  have hx : ContDiffAt ℝ 1 (fun z => Xa (c z) (column (u z))) x :=
    (hj.smul hw.snd.snd.fst).add (ContDiffAt.sum fun i _ => (hk i).smul (hRi i))
  have ha : ContDiffAt ℝ 1 (fun z => Gₐ (c z) (column (u z))) x :=
    (hj.smul hx).sub (hw.snd.fst.fst.smul hR)
  have hi (i : ι) : ContDiffAt ℝ 1 (fun z => Gᵢ (c z) (column (u z)) i) x :=
    (hj.smul (hy i)).sub ((hk i).smul hR)
  unfold baseSquare
  exact ((hNorm.contDiffAt.comp x hw.fst).add (hp.pow 2)).add (testedPair_smooth hA ha ha hi)

namespace Window

variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] {m : Measure Ω}
  {e : κ → D} {t a : κ} {y : ι → κ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {X : ℝ → Ω → D} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {χ : Ω → ℝ}
  {K : Set (Q ι E)} {M H C t₀ t₁ τ : ℝ} {B : Finset (List κ)} {d N : ℕ}

theorem geo_continuous
    (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (α : List κ) :
    Continuous (fun z =>
      ((h z).jet ψ α (χ z) (Frozen.rows e t a y b q r (X τ z) α)).geoRate) := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hf (z : Ω) : ContDiffAt ℝ 1 (baseSquare e q r φ ψ b S α) (X τ z) :=
    baseSquare_smooth e α w.graph w.slab.field w.slab.position
      (h z).regular (w.metric _ (w.here τ ht z)) w.norm
  exact (w.cutoff.pow 2).mul (line_deriv_continuous (e t) hx hf)

end Window
end Cusp.StripNorm
