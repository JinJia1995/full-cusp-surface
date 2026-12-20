import BoxFamily
import ChartSpacing
import EntryEnvelope

/-!
# Regular graph solutions and their restrictions

An interval records the equations, positivity of the spacing (in AtPoint)
and transverse periodicity. It carries no bound on the distance to the
reference graph and no constants from the energy argument.
-/
namespace Cusp.StripNorm
open Set MeasureTheory Strip Frame Chain Weights
open scoped ContDiff
noncomputable section

variable {ι E κ D Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

structure GraphInterval (e : κ → D) (t a : κ) (y : ι → κ)
    (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (X : ℝ → Ω → D) (r : D → Q ι E) (l : D →L[ℝ] ℝ) (A : E → E →L[ℝ] E)
    (U₀ : E) (period : ι → D) (t₀ Tmax : ℝ) where
  stop : ℝ
  time : stop ∈ Icc t₀ Tmax
  q : D → Q ι E
  φ : D → ℝ
  U : D → E
  periodic : ∀ i, Function.Periodic q (period i)
  eqn : ∀ s ∈ Icc t₀ stop, ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X s z)

variable {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E} {l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {U₀ : E} {t₀ Tmax : ℝ} {period : ι → D}

namespace GraphInterval
variable {X : ℝ → Ω → D}
  (g : GraphInterval e t a y b S X r l A U₀ period t₀ Tmax)

def restrict (v : ℝ) (hv : v ∈ Icc t₀ g.stop) :
    GraphInterval e t a y b S X r l A U₀ period t₀ Tmax where
  stop := v
  time := ⟨hv.1,hv.2.trans g.time.2⟩
  q := g.q
  φ := g.φ
  U := g.U
  periodic := g.periodic
  eqn s hs := g.eqn s ⟨hs.1,hs.2.trans hv.2⟩

theorem initial (z : Ω) : AtPoint e t a y b g.q r g.φ l g.U A U₀ S (X t₀ z) :=
  g.eqn _ ⟨le_rfl,g.time.1⟩ z

variable [Fintype κ] [DecidableEq κ] [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]

def low (d : ℕ) (ψ : D → ℝ) (s : ℝ) :=
  envelope d e (join (g.q-r) (g.φ-ψ)) X s

theorem low_continuous (d : ℕ) {ψ : D → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hX : Continuous (Function.uncurry X)) : Continuous (g.low d ψ) := by
  have h := g.initial (Classical.arbitrary Ω)
  exact envelope_cont d e (join_smooth (h.graph.sub h.ref) (h.position.sub hψ)) hX

theorem close_value {d : ℕ} {ψ : D → ℝ} {s ρ : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hX : Continuous (Function.uncurry X))
    (hlo : g.low d ψ s ≤ ρ) (z : Ω) : ‖g.q (X s z) - r (X s z)‖ ≤ ρ := by
  have h := g.initial z
  have hn : ([] : List κ).length < 7 * sob d := by simp only [List.length_nil,sob]; omega
  exact (norm_fst_le _).trans ((envelope_le d e
    (join_smooth (h.graph.sub h.ref) (h.position.sub hψ)) hX).mp hlo [] hn z)

variable [MeasurableSpace Ω]

def side (m : Measure Ω) (N : ℕ) (ψ : D → ℝ) (left right : Set Ω) (s : ℝ) :=
  (∫ z in left, plain N e X (fun _ => g.q-r) (fun _ => g.φ-ψ) s z ∂m) +
  (∫ z in right, plain N e X (fun _ => g.q-r) (fun _ => g.φ-ψ) s z ∂m)

def energy (m : Measure Ω) (d N : ℕ) (ψ : D → ℝ) (s : ℝ) :=
  stripSize m (leastSpacing (graphJ g.q X)) (graphJ g.q X) d N e t X (g.q-r) (g.φ-ψ) s

end GraphInterval

namespace BoxSetup
variable {n : ℕ} {lo up : Point n} {χ : Icc lo up → ℝ}
  {X : ℝ → Icc lo up → D} {left right : Set (Icc lo up)} {width : ℝ}
  (box : BoxSetup lo up (graphJ r X) e t a y X r r χ left right t₀ Tmax 0 width)

def periodVector (i : ι) : D :=
  (up (box.transverse i) - lo (box.transverse i)) • box.L (Pi.single (box.transverse i) 1)

def onInterval
    (g : GraphInterval e t a y b S X r l A U₀ box.periodVector t₀ Tmax) (j : ℝ) :
    BoxSetup lo up (graphJ g.q X) e t a y X g.q r χ left right t₀ g.stop j width where
  origin := box.origin
  L := box.L
  label := box.label
  transverse := box.transverse
  profile := box.profile
  rate := box.rate
  ordered := box.ordered
  fits := box.fits
  chart := box.chart
  normal := box.normal
  tangent := box.tangent
  distinct := box.distinct
  directions := box.directions
  graph_period := g.periodic
  ref_period := box.ref_period
  cutoff := box.cutoff
  lower := box.lower
  upper := box.upper
  deriv := box.deriv
  cont := box.cont
  support := box.support
  left_band := box.left_band
  right_band := box.right_band

end BoxSetup
end
end Cusp.StripNorm
