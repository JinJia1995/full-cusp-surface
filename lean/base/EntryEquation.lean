import Physical

/-!
# The physical time derivative on a regular chart

At a fixed physical position the equation expresses the time derivative
in terms of the value and spatial first derivatives. We retain the
identity on a neighborhood of the point so it can be differentiated.
-/
namespace Cusp.FromGraph
open Frame Normal Chain
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

def spatialJet (e : κ → D) (a : κ) (y : ι → κ) (u : D → E) (x : D) : E × E × (ι → E) :=
  (u x, directional e a u x, fun i => directional e (y i) u x)

variable [Fintype ι] {s : Symbols ι E} {A : E → E →L[ℝ] E}

def evolution (s : Symbols ι E) (A : E → E →L[ℝ] E) (p : E × E × (ι → E)) : E :=
  -(A p.1 p.2.1 + ∑ i, s.D i p.1 (p.2.2 i))

theorem evolution_smooth {p : E × E × (ι → E)} (hA : ContDiffAt ℝ ∞ A p.1)
    (hD : ∀ i, ContDiffAt ℝ ∞ (s.D i) p.1) :
    ContDiffAt ℝ ∞ (evolution s A) p := by
  have h : ContDiffAt ℝ ∞ id p := contDiffAt_id
  have hy (i : ι) : ContDiffAt ℝ ∞ (fun z : E × E × (ι → E) => z.2.2 i) p :=
    contDiffAt_pi.mp h.snd.snd i
  exact (((hA.comp p h.fst).clm_apply h.snd.fst).add
    (ContDiffAt.sum fun i _ => ((hD i).comp p h.fst).clm_apply (hy i))).neg

variable {e : κ → D} {t a : κ} {y : ι → κ} {q : D → Q ι E}
  {Φ : D → ℝ} {l : D →L[ℝ] ℝ} {u : D → E} {x : D}

theorem Physical.entry_time (h : Physical e t a y s q Φ l u A x) :
    directional e t u =ᶠ[𝓝 (graphMap e a l Φ x)] evolution s A ∘ spatialJet e a y u := by
  filter_upwards [h.solution] with z hz
  have eq := hz.2
  rw [add_assoc] at eq
  exact eq_neg_of_add_eq_zero_left eq

end
end Cusp.FromGraph
