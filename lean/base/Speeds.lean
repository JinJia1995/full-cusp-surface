import Compatible
import SymbolJets

/-!
# Derivatives of the characteristic speed on the graph

The speed depends only on U and K. First split its derivative in an
arbitrary direction into the state and slope variations. The equality
of mixed derivatives of Φ then puts both formulas in terms of transverse
derivatives of the geometry.
-/

namespace Cusp.FromGraph.Compatible

open Frame Normal

variable {κ ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {e : κ → D} {a : κ} {y : ι → κ} {s : Symbols ι E}
  {u v : D → Q ι E} {Φ : D → ℝ} {x : D} (h : Compatible e a y s u v Φ x)

include h

theorem speed_at :
    DifferentiableAt ℝ (fun z => s.Λ (Symbols.uk (u z))) x := by
  have hu := h.graph_at.hasFDerivAt
  exact ((h.regular.Λ.differentiableAt (by simp)).hasFDerivAt.comp x
    (hu.fst.prodMk hu.snd.fst.snd)).differentiableAt

variable [DecidableEq ι]

/-- The reference slope is locally zero. Thus its derivative cancels
when writing the slope variation in terms of the graph difference. -/
theorem speed_direction (k : κ) :
    Chain.mixed e [k] (fun z => s.Λ (Symbols.uk (u z))) x =
      (s.model (u x)).L (Chain.mixed e [k] u x).1 +
      ∑ i, (s.coeff (u x)).d i * (G ι E (Chain.mixed e [k] (u - v) x)).2 i := by
  have hu := h.graph_at.hasFDerivAt
  have hd := (h.regular.Λ.differentiableAt (by simp)).hasFDerivAt.comp x
    (hu.fst.prodMk hu.snd.fst.snd)
  have hk : (G ι E (Chain.mixed e [k] (u - v) x)).2 = (G ι E (Chain.mixed e [k] u x)).2 :=
    projected e k ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (G ι E))
      h.graph_at h.reference_at (h.plane.mono fun _ hz => hz.2)
  change fderiv ℝ (s.Λ ∘ fun z => ((u z).1, (u z).2.1.2)) x (e k) = _
  rw [hd.fderiv]
  change fderiv ℝ s.Λ (Symbols.uk (u x))
    ((Chain.mixed e [k] u x).1, (G ι E (Chain.mixed e [k] u x)).2) = _
  have hs (w : E) (p : ι → ℝ) : (w, p) = (w, (0 : ι → ℝ)) + ((0 : E), p) := by simp
  rw [hs, map_add, Symbols.speed_slope, Symbols.model_L, hk]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- The label derivative of Kᵢ is the transverse derivative of J. -/
theorem speed_a :
    Chain.mixed e [a] (fun z => s.Λ (Symbols.uk (u z))) x =
      (s.model (u x)).L ((s.coeff (u x)).R + (s.coeff (u x)).J • (s.coeff (u x)).V) +
      ∑ i, (s.coeff (u x)).d i * (G ι E (Chain.mixed e [y i] (u - v) x)).1 := by
  have ha : (Chain.mixed e [a] u x).1 =
      (s.coeff (u x)).R + (s.coeff (u x)).J • (s.coeff (u x)).V := by
    have he := h.state_a.self_of_nhds
    change fderiv ℝ (fun z => (u z).1) x (e a) = _ at he
    rw [h.graph_at.hasFDerivAt.fst.fderiv] at he
    exact he
  rw [h.speed_direction, ha]
  simp only [h.label_slope]

/-- Slope symmetry gives the same transverse transport directions
for each of the components of K. -/
theorem speed_y (i : ι) :
    Chain.mixed e [y i] (fun z => s.Λ (Symbols.uk (u z))) x =
      (s.model (u x)).L ((s.model (u x)).W i) +
      ∑ j, (s.coeff (u x)).d j * (G ι E (Chain.mixed e [y j] (u - v) x)).2 i := by
  rw [h.speed_direction, h.transverse]
  change _ = (s.model (u x)).L ((H ι E (u x)).2 i) + _
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ =>
    congrArg ((s.coeff (u x)).d j * ·) (h.symmetric_slopes i j))

end Cusp.FromGraph.Compatible
