import LowerRange
import PhysicalRates

/-!
# First derivatives of the forms in the normal multiplier

The three forms are S, SM and SM², where M acts on the first argument.
They are defined on the graph state space. Their restrictions to a
coordinate line agree locally with the forms in the multiplier jet.
We bound the derivatives of the state space forms on a compact set
before making any choice of the multiplier or its parameter space.
-/

namespace Cusp.StripNorm
open Chain Frame
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E} {K : Set (Q ι E)}
  {e : κ → D} {q : D → Q ι E} {x : D} {L : ℝ}

def matrixB (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E) (z : Q ι E) :=
  (S z).comp (b.coeff z).M

def matrixQ (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E) (z : Q ι E) :=
  (matrixB b S z).comp (b.coeff z).M

structure MatrixFirst (e : κ → D) (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (q : D → Q ι E) (x : D) (L : ℝ) : Prop where
  speed : |(b.coeff (q x)).σ| ≤ L
  metric : ‖S (q x)‖ ≤ L
  normal : ‖matrixB b S (q x)‖ ≤ L
  dJ : ∀ i, |directional e i (fun u => (b.coeff (q u)).J) x| ≤ L
  dσ : ∀ i, |directional e i (fun u => (b.coeff (q u)).σ) x| ≤ L
  dA : ∀ i, ‖deriv (fun s => S (q (FromGraph.line x (e i) s))) 0‖ ≤ L
  dB : ∀ i, ‖deriv (fun s => matrixB b S (q (FromGraph.line x (e i) s))) 0‖ ≤ L
  dQ : ∀ i, ‖deriv (fun s => matrixQ b S (q (FromGraph.line x (e i) s))) 0‖ ≤ L

set_option maxHeartbeats 750000 in
theorem matrix_range (e : κ → D) (hk : IsCompact K) (hb : ∀ z ∈ K, b.RegularAt z)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (q : D → Q ι E), ContDiff ℝ ∞ q → ∀ x, q x ∈ K →
      (∀ i, ‖directional e i q x‖ ≤ R) → MatrixFirst e b S q x L := by
  have hm (z : Q ι E) (hz : z ∈ K) : ContDiffAt ℝ 1 (fun u => (b.coeff u).M) z :=
    (hb z hz).smooth.M.of_le (by simp)
  have hsB (z : Q ι E) (hz : z ∈ K) : ContDiffAt ℝ 1 (matrixB b S) z :=
    (hs z hz).clm_comp (hm z hz)
  have hsQ (z : Q ι E) (hz : z ∈ K) : ContDiffAt ℝ 1 (matrixQ b S) z :=
    (hsB z hz).clm_comp (hm z hz)
  obtain ⟨j,hj⟩ := FirstRange.entry hk R (fun z => (b.coeff z).J)
    (fun z hz => (hb z hz).smooth.J)
  obtain ⟨s,hσ⟩ := FirstRange.entry hk R (fun z => (b.coeff z).σ)
    (fun z hz => (hb z hz).smooth.σ)
  obtain ⟨m,u,hA⟩ := lower_first_bound hk hs R
  obtain ⟨n,v,hB⟩ := lower_first_bound hk hsB R
  obtain ⟨_,w,hQ⟩ := lower_first_bound hk hsQ R
  let bounds : Finset ℝ := {0,j,s,m,u,n,v,w}
  obtain ⟨L,hL⟩ := bounds.bddAbove
  refine ⟨L,hL (by simp [bounds]),?_⟩
  intro q hq x hx hd
  have hsL : s ≤ L := hL (by simp [bounds])
  refine ⟨?_, (hA _ hx).1.trans (hL (by simp [bounds])),
    (hB _ hx).1.trans (hL (by simp [bounds])), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hσ _ hx).1.trans hsL
  · intro i
    rw [← Real.norm_eq_abs]
    exact (FirstRange.along hq hd i (hb _ hx).smooth.J (hj _ hx).2).trans (hL (by simp [bounds]))
  · intro i
    rw [← Real.norm_eq_abs]
    exact (FirstRange.along hq hd i (hb _ hx).smooth.σ (hσ _ hx).2).trans hsL
  · intro i
    exact (geoForm_line (hs _ hx) hq hd i).trans ((hA _ hx).2.trans (hL (by simp [bounds])))
  · intro i
    exact (geoForm_line (hsB _ hx) hq hd i).trans ((hB _ hx).2.trans (hL (by simp [bounds])))
  · intro i
    exact (geoForm_line (hsQ _ hx) hq hd i).trans ((hQ _ hx).2.trans (hL (by simp [bounds])))

variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}

/-- Only the values of the forms near the base point matter for the
derivatives. No differentiation of the chosen parameter is required. -/
theorem MatrixFirst.on_line (h : MatrixFirst e b S q x L) (i : κ) (k : ℝ → T)
    (hg : ∀ᶠ s in 𝓝 (0 : ℝ), let z := q (FromGraph.line x (e i) s)
      f.A (k s) = S z ∧ f.M (k s) = (b.coeff z).M) :
    ‖deriv (fun s => f.A (k s)) 0‖ ≤ L ∧
    ‖deriv (fun s => LowTest.B f (k s)) 0‖ ≤ L ∧
    ‖deriv (fun s => LowTest.Q f (k s)) 0‖ ≤ L := by
  have ha : (fun s => f.A (k s)) =ᶠ[𝓝 0] (fun s => S (q (FromGraph.line x (e i) s))) :=
    hg.mono fun _ hs => hs.1
  have hb : (fun s => LowTest.B f (k s)) =ᶠ[𝓝 0]
      (fun s => matrixB b S (q (FromGraph.line x (e i) s))) := by
    filter_upwards [hg] with s hs
    rw [LowTest.B,hs.1,hs.2]
    rfl
  have hq : (fun s => LowTest.Q f (k s)) =ᶠ[𝓝 0]
      (fun s => matrixQ b S (q (FromGraph.line x (e i) s))) := by
    filter_upwards [hg,hb] with s hs he
    rw [LowTest.Q,he,hs.2]
    rfl
  rw [ha.deriv_eq,hb.deriv_eq,hq.deriv_eq]
  exact ⟨h.dA i,h.dB i,h.dQ i⟩

end
end Cusp.StripNorm
