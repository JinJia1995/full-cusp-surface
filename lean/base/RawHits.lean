import RawEntries
import FullBound

/-!
# State and geometry coordinates in a first coefficient derivative

After one derivative hits a coefficient, the geometry coordinate uses
the weight of the new word. For a normal derivative of V or W, the
solved equation gives the original weight with a loss of three tenths.
-/

namespace Cusp.StripNorm.Setup
open MeasureTheory Slice Chain Frame
open scoped ContDiff Topology

variable {ι E κ D Ω T : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {P : Family T Ω} {d N : ℕ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : T → Ω → D} {q r : T → D → Q ι E} {f φ ψ : T → D → ℝ}
  {K U : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ : ℝ}
  {b : Normal.Symbols ι E} {α : List κ}

/-- The geometry coordinates vanish on the state block. This gives an
unweighted estimate for any replacement direction. -/
theorem raw_shifted (h : Setup m P d N e t X q r f K B L C D₀)
    (p : NormalRows.Region b K U) (hn : α.length = N) (l' : κ) (k : GIndex ι) :
    Composition.Shifted m P d e t l' X q r α (grow ι E k) :=
  (h.data p.compact).shift_geometry l' (grow ι E k) (πH ι E) (grow_πH k) hn
    (fun _ hh => h.energy.geom_control hh.le)

variable [DecidableEq ι] [FiniteDimensional ℝ E] {l : D →L[ℝ] ℝ} {r₀ : T → D → E}
  {A : E → E →L[ℝ] E} {U₀ : E}

/-- On the smaller compact set the solved equation is regular. The
plane reference belongs to that set because its state block vanishes. -/
theorem raw_recovered (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K U)
    (hφ : ∀ s, ContDiff ℝ ∞ (φ s))
    (hc : ∀ s z, FromGraph.ChartData e t a y b (q s) (r s) (φ s) l (r₀ s) A U₀ (X s z))
    (hy : ∀ i, y i ≠ t) (hL : L ≤ p.radius) (hn : α.length = N) (k : HIndex ι E) :
    Composition.Recovered m P d e t a X q r α (hrow ι E k) := by
  have hd := h.data p.compact
  have he := p.evolution_on_slice hd h.spacing hφ hc
  have hplane (s : T) (z : Ω) := (hc s z).plane.self_of_nhds.1
  have hsmall (s : T) (z : Ω) : ‖H ι E (q s (X s z))‖ ≤ p.radius := by
    have hw := h.low [] (by simp [Weights.sob]) s z
    have hq : H ι E (q s (X s z)) = H ι E ((q s - r s) (X s z)) := by
      rw [Pi.sub_apply, map_sub, hplane, sub_zero]
    rw [hq]
    exact (norm_snd_le _).trans ((norm_snd_le _).trans (hw.trans hL))
  have hr := p.restrict_data hd hsmall hplane
  exact NormalRows.from_evolution (hcoord ι E k) hr p.domain
    (fun _ hz => p.inside hz.1) p.smooth hy h.spacing h.top
    (fun _ hh => h.energy.geom_control hh.le)
    (fun z hz => (p.admissible z hz).some) he hn

end Cusp.StripNorm.Setup
