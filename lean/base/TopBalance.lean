import TopMatch
import OrderBalance

/-!
# The upper balance for the physical chart

The derivative of the spacing computed from the commuted graph is
the derivative in the time estimate, also at the initial slice.
The two coefficient bounds and the spatial integral of the signed
remainder are separated from this identification.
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

omit [DecidableEq ι] in
theorem ChartPatch.spacing_rate (w : ChartPatch e t X q r φ ψ b S η χ t₀ t₁)
    (ht : τ ∈ Ico t₀ t₁) (z : Ω)
    (hs : ∀ s ∈ Icc t₀ t₁, (q (X s z)).2.1.1 = J s z)
    {v : ℝ} (hv : HasDerivAt (fun s => J s z) v τ) :
    directional e t (fun u => (q u).2.1.1) (X τ z) = v := by
  have hq : DifferentiableAt ℝ (fun u => (q u).2.1.1) (X τ z) :=
    ((contDiff_infty_iff_fderiv.mp w.graph).1 _).snd.fst.fst
  have hD := hq.hasFDerivAt.comp_hasDerivAt τ (w.velocity τ ht z)
  have hmem : τ ∈ Icc t₀ t₁ := ⟨ht.1,ht.2.le⟩
  have hu := uniqueDiffOn_Icc (ht.1.trans_lt ht.2) τ hmem
  have hJ : HasDerivWithinAt (fun s => (q (X s z)).2.1.1) v (Icc t₀ t₁) τ :=
    hv.hasDerivWithinAt.congr hs (hs τ hmem)
  exact (hD.hasDerivWithinAt.derivWithin hu).symm.trans (hJ.derivWithin hu)

variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] {m : Measure Ω}
  {Jt : ℝ → Ω → ℝ} {CB CD ρ err : ℝ}

def topJets (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (φ ψ : D → ℝ) (S : Q ι E → LocalEnergy.Form E)
    (χ : Ω → ℝ) (X : ℝ → Ω → D) (τ : ℝ)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) (L : List κ → Ω → Coupling.Pieces ι E) (α : List κ) (z : Ω) :=
  (h z).jet ψ α (χ z) (L α z)

structure TopBudget (m : Measure Ω) (d N : ℕ) (t : κ) (ρ CB CD err : ℝ)
    (u : List κ → Ω → TopTest.Jet ι E) : Prop where
  pos : 0 < CB
  localTerm : ∀ α ∈ topWords κ N, ∀ z, let j := u α z
    Coupling.square j.A j.lz j.lb ≤ CB^2 *
      Coupling.square j.A (j.c.Z j.u) (Corrected.B j.c j.u)
  defect : ∀ α ∈ topWords κ N, ∀ z, ∀ v, let j := u α z
    |ColumnFlux.defect j.b j.S v| ≤ CD * j.A v v
  integrable : ∀ α ∈ topWords κ N, Integrable (fun z => (u α z).rest) m
  total : Orders.weighted (topWords κ N) (topPower d N t) ρ
    (fun α => ∫ z, (u α z).rest ∂m) ≤ err

set_option maxHeartbeats 600000 in
def ChartPatch.high (w : ChartPatch e t X q r φ ψ b S η χ t₀ t₁)
    (ht : τ ∈ Ico t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (hs : ∀ s ∈ Icc t₀ t₁, ∀ z, (q (X s z)).2.1.1 = J s z)
    (hv : ∀ z, HasDerivAt (fun s => J s z) (Jt τ z) τ)
    (L : List κ → Ω → Coupling.Pieces ι E)
    (g : TopBudget m d N t ρ CB CD err (topJets e t a y b q r φ ψ S χ X τ h L)) :
    Balances.Upper m (topWords κ N) (topPower d N t) (timeCount t)
      (w.word N) (J τ) (Jt τ) τ ρ (2*CB+CD) err := by
  let u := topJets e t a y b q r φ ψ S χ X τ h L
  have hj (α : List κ) (z : Ω) : (u α z).c.J = J τ z := hs τ ⟨ht.1,ht.2.le⟩ z
  have hd (α : List κ) (z : Ω) : (u α z).dJ .t = Jt τ z :=
    w.spacing_rate ht z (fun s h' => hs s h' z) (hv z)
  have eq (α : List κ) (ha : α ∈ topWords κ N) (z : Ω) :
      (w.word N α).val τ z = (u α z).value ∧ (w.word N α).rate τ z = (u α z).rate :=
    w.top ⟨ht.1,ht.2.le⟩ z (h z) α (mem_topWords.mp ha) (L α z)
  refine ⟨fun α z => (u α z).z2,fun α z => (u α z).s2,fun α z => (u α z).rest,
    fun α _ z => (u α z).bounds.1,fun α _ z => (u α z).bounds.2.1,
    ?_,?_,g.integrable,g.total⟩
  · intro α ha z
    rw [(eq α ha z).1, ← hj α z]
    exact (u α z).bounds.2.2
  · intro α ha z
    rw [(eq α ha z).2, ← hd α z]
    exact (u α z).local_bound g.pos (g.localTerm α ha z) (g.defect α ha z)

end
end Cusp.StripNorm
