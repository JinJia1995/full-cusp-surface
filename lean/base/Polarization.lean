import Compatible

/-!
# Material differentiation of the polarization

Take the derivative at the vector e_t + σ e_a. This differentiates
the state, the slope, the spacing and V, with σ evaluated at the base
point. The derivative of σ enters separately when commuting D with ∂ₐ.
-/
namespace Cusp.FromGraph
open Frame Normal
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {s : Symbols ι E}
  {u v : D → Q ι E} {x : D} {Φ : D → ℝ}

def longitudinal (s : Symbols ι E) (p : Q ι E) : E :=
  s.R (Symbols.uk p) + p.2.1.1 • p.2.2.1

namespace Compatible
variable (h : Compatible e a y s u v Φ x)
include h

omit [DecidableEq ι] in
theorem longitudinal_at : DifferentiableAt ℝ (longitudinal s ∘ u) x := by
  have hu := h.graph_at.hasFDerivAt
  have hr := (h.regular.R.differentiableAt (by simp)).hasFDerivAt.comp x
    (hu.fst.prodMk hu.snd.fst.snd)
  exact (hr.add (hu.snd.fst.fst.smul hu.snd.snd.fst)).differentiableAt

theorem along_longitudinal (w : D) :
    fderiv ℝ (longitudinal s ∘ u) x w =
      (s.model (u x)).RU (fderiv ℝ u x w).1 +
      slope (s.coeff (u x)) (fderiv ℝ u x w).2.1.2 +
      ((s.coeff (u x)).J • (fderiv ℝ u x w).2.2.1 +
        (fderiv ℝ u x w).2.1.1 • (s.coeff (u x)).V) := by
  have hu := h.graph_at.hasFDerivAt
  have hr := (h.regular.R.differentiableAt (by simp)).hasFDerivAt.comp x
    (hu.fst.prodMk hu.snd.fst.snd)
  have hf := hr.add (hu.snd.fst.fst.smul hu.snd.snd.fst)
  exact (DFunLike.congr_fun hf.fderiv w).trans
    (congrArg (fun p : E => p + ((s.coeff (u x)).J • (fderiv ℝ u x w).2.2.1 +
      (fderiv ℝ u x w).2.1.1 • (s.coeff (u x)).V))
      (polarization_split s (u x) (fderiv ℝ u x w).1 (fderiv ℝ u x w).2.1.2))

set_option maxHeartbeats 800000 in
theorem material_F (t : κ) (σ : ℝ) (b : E)
    (ht : Chain.mixed e [t] (fun z => (u z).1) x = -b - σ • longitudinal s (u x)) :
    Chain.mixed e [t] (longitudinal s ∘ u) x + σ • Chain.mixed e [a] (longitudinal s ∘ u) x =
      -(s.model (u x)).RU b +
      slope (s.coeff (u x)) (fun i => Chain.mixed e [t] (fun z => (u z).2.1.2 i) x +
        σ * Chain.mixed e [a] (fun z => (u z).2.1.2 i) x) +
      (Chain.mixed e [t] (fun z => (u z).2.1.1) x +
        σ * Chain.mixed e [a] (fun z => (u z).2.1.1) x) • (s.coeff (u x)).V +
      (s.coeff (u x)).J • ((H ι E (Chain.mixed e [t] (u-v) x)).1 +
        σ • (H ι E (Chain.mixed e [a] (u-v) x)).1) := by
  have hu := h.graph_at.hasFDerivAt
  let w := e t + σ • e a
  have hU : (fderiv ℝ u x w).1 = -b := by
    have ha := h.state_a.self_of_nhds
    change fderiv ℝ (fun z => (u z).1) x (e t) = _ at ht
    change fderiv ℝ (fun z => (u z).1) x (e a) = longitudinal s (u x) at ha
    rw [← show fderiv ℝ (fun z => (u z).1) x w = (fderiv ℝ u x w).1 from
      DFunLike.congr_fun hu.fst.fderiv w]
    rw [show w = e t + σ • e a by rfl, map_add, map_smul, ht, ha, sub_add_cancel]
  have hk (i : ι) := (hasFDerivAt_pi'.mp hu.snd.fst.snd i).fderiv
  rw [h.state, h.state]
  change fderiv ℝ (longitudinal s ∘ u) x (e t) + σ •
    fderiv ℝ (longitudinal s ∘ u) x (e a) = _
  rw [← map_smul, ← map_add, h.along_longitudinal, hU, map_neg]
  have hK : (fderiv ℝ u x w).2.1.2 = fun i => Chain.mixed e [t] (fun z => (u z).2.1.2 i) x +
      σ * Chain.mixed e [a] (fun z => (u z).2.1.2 i) x := by
    funext i
    change _ = fderiv ℝ (fun z => (u z).2.1.2 i) x (e t) +
      σ * fderiv ℝ (fun z => (u z).2.1.2 i) x (e a)
    rw [hk i, show w = e t + σ • e a by rfl, map_add, map_smul]
    rfl
  have hJ : (fderiv ℝ u x w).2.1.1 = Chain.mixed e [t] (fun z => (u z).2.1.1) x +
      σ * Chain.mixed e [a] (fun z => (u z).2.1.1) x := by
    change _ = fderiv ℝ (fun z => (u z).2.1.1) x (e t) +
      σ * fderiv ℝ (fun z => (u z).2.1.1) x (e a)
    rw [hu.snd.fst.fst.fderiv, show w = e t + σ • e a by rfl, map_add, map_smul]
    rfl
  have hV : (fderiv ℝ u x w).2.2.1 = (H ι E (Chain.mixed e [t] u x)).1 +
      σ • (H ι E (Chain.mixed e [a] u x)).1 := by
    rw [show w = e t + σ • e a by rfl, map_add, map_smul]
    rfl
  rw [hK, hJ, hV]
  abel

end Compatible
end
end Cusp.FromGraph
