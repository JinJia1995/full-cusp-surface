import LocalOperator
import BracketBound
import LocalState
import TopMatch

/-!
# The local square at top order

The input norm is recovered from the graph columns by the inverse
estimate. The operator bounds then control one state vector and each
transverse vector separately. Summing their squares accounts for the
factor one plus the number of transverse directions.
-/
namespace Cusp.StripNorm

open Chain Frame Equivalence
noncomputable section

def localFactor (ι : Type*) [Fintype ι] (H P : ℝ) :=
  H * ((1 + (Fintype.card ι : ℝ)) * (LocalOperator.cost ι P (BracketBound.C ι P)) ^ 2)

def localCost (ι : Type*) [Fintype ι] (M H P : ℝ) :=
  1 + Real.sqrt (localFactor ι H P * (H * columnCost M))

theorem localCost_pos (ι : Type*) [Fintype ι] (M H P : ℝ) :
    0 < localCost ι M H P :=
  add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)

theorem localCost_sq (ι : Type*) [Fintype ι] (M H P : ℝ) :
    localFactor ι H P * (H * columnCost M) ≤ localCost ι M H P ^ 2 :=
  (Real.sqrt_le_left (localCost_pos ι M H P).le).mp (le_add_of_nonneg_left zero_le_one)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M H P : ℝ}

theorem local_family_square {S : LocalEnergy.Form E} (hS : ∀ v, Compare H (S v v) (‖v‖ ^ 2))
    {z : E} {y : ι → E} {ρ : ℝ}
    (hz : ‖z‖ ≤ LocalOperator.cost ι P (BracketBound.C ι P) * ρ)
    (hy : ∀ i, ‖y i‖ ≤ LocalOperator.cost ι P (BracketBound.C ι P) * ρ) :
    Coupling.square S z y ≤ localFactor ι H P * ρ ^ 2 := by
  let C := LocalOperator.cost ι P (BracketBound.C ι P)
  have hH : 0 ≤ H := zero_le_one.trans (hS z).one
  have hs : Equivalence.sq y ≤ (Fintype.card ι : ℝ) * (C * ρ) ^ 2 := by
    calc
      _ ≤ ∑ _i : ι, (C * ρ) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hy i) 2
      _ = _ := by simp
  refine (LocalState.metric hS z y).forward.trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) hs) hH).trans_eq ?_
  change H * ((C * ρ) ^ 2 + (Fintype.card ι : ℝ) * (C * ρ) ^ 2) =
    H * ((1 + (Fintype.card ι : ℝ)) * C ^ 2) * ρ ^ 2
  ring

/-- The inverse comparison uses the projected state relation in addition
to the three label identities already present in the column jet. -/
theorem jet_local_square (j : TopTest.Jet ι E) {s : ℝ}
    (he : Bounds j.c s M) (hl : Lower j.c s) (hs : 0 < s)
    (hS : ∀ v, Compare H (j.A v v) (‖v‖ ^ 2)) (hj : j.c.J ≤ 1)
    (h0 : j.c.ℓ j.u.v = 0) (hP : 1 ≤ P) (hb : LocalOperator.Bounds j.c j.δ P)
    (hR : ∀ ν, ‖j.dR ν‖ ≤ P) (hJ : ∀ ν, |j.dJ ν| ≤ P)
    (hv : ‖j.L.v‖ ≤ P * LocalOperator.size j.c j.u)
    (hc : ∀ i, ‖j.L.compat i‖ ≤ P * LocalOperator.size j.c j.u)
    (hk : ∀ i, |j.L.k i| ≤ P * LocalOperator.size j.c j.u) :
    Coupling.square j.A j.lz j.lb ≤ localCost ι M H P ^ 2 *
      Coupling.square j.A (j.c.Z j.u) (Corrected.B j.c j.u) := by
  have hg := BracketBound.bound (dV := fun ν => (j.δ ν).V) hP j.positive hj
    hb.normal hb.speed hb.transverse hb.polar hb.dV hR hJ
  obtain ⟨hz,hy⟩ := LocalOperator.bounds (u := j.u) (L := j.L) hb hP j.positive hj
    j.normR j.normV j.normW hg hv hc hk
  have hr := LocalState.bound_sq (u := j.u) he hl hs hS j.positive h0 j.normW j.normR j.normV
  have hH : 0 ≤ H := zero_le_one.trans (hS 0).one
  have hf : 0 ≤ localFactor ι H P := by unfold localFactor; positivity
  have hn : 0 ≤ Coupling.square j.A (j.c.Z j.u) (Corrected.B j.c j.u) :=
    add_nonneg (j.pos _) (Finset.sum_nonneg fun _ _ => j.pos _)
  refine (local_family_square (P := P) hS hz hy).trans
    ((mul_le_mul_of_nonneg_left hr hf).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (localCost_sq ι M H P) hn

variable [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K : Set (Q ι E)}
  {κ D : Type*} [DecidableEq κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

/-- On the actual graph the constant is common to all derivative words. -/
theorem AtPoint.local_square (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (g : UniformTest b S K M H) (hk : q x ∈ K) (hj : (q x).2.1.1 ≤ 1)
    (ψ : D → ℝ) (α : List κ) (ξ : ℝ) (L : Coupling.Pieces ι E)
    (hP : 1 ≤ P) (hb : LocalOperator.Bounds (b.coeff (q x)) (lineChange e t a y b q x) P)
    (hR : ∀ ν, ‖(lineVariation e t a y b q x ν).R‖ ≤ P)
    (hJ : ∀ ν, |(lineVariation e t a y b q x ν).J| ≤ P)
    (hv : ‖L.v‖ ≤ P * LocalOperator.size (b.coeff (q x)) (column (mixed e α (q - r) x)))
    (hc : ∀ i, ‖L.compat i‖ ≤ P * LocalOperator.size (b.coeff (q x)) (column (mixed e α (q - r) x)))
    (hk' : ∀ i, |L.k i| ≤ P * LocalOperator.size (b.coeff (q x)) (column (mixed e α (q - r) x))) :
    let j := h.jet ψ α ξ L
    Coupling.square j.A j.lz j.lb ≤ localCost ι M H P ^ 2 *
      Coupling.square j.A (j.c.Z j.u) (Corrected.B j.c j.u) := by
  obtain ⟨s,hs,hl⟩ := g.estimates
  obtain ⟨he,hi⟩ := hl _ hk h.positive.le hj
  exact jet_local_square (h.jet ψ α ξ L) he hi hs (g.form _ hk) hj
    (h.chart.columns h.graph h.ref h.positive.ne' α).1 hP hb hR hJ hv hc hk'

end
end Cusp.StripNorm
