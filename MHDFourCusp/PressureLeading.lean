import MHDFourCusp.PressureCommutator

/-!
# The leading terms of the five MHD pressure rows

The first variation of the row at fixed first derivatives is taken
only in (V,W). A singleton hit on the time matrix contributes just
the time derivative of J in the V equation, with the exact count of
time letters. Both calculations take place before any estimates.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (Chart Eigen HasD)
open PressureEnergy (Col Errors)
open scoped ContDiff

/-- Projection onto the three entries for V, compatibility and K. -/
def fine : Rows →L[ℝ] Block :=
  (ContinuousLinearMap.fst ℝ Block Block).comp (ContinuousLinearMap.snd ℝ ℝ (Block × Block))

def pieces (u : Block) : Coupling.Pieces (Fin 2) State := ⟨u.1,u.2.1,u.2.2⟩

def leading (b : Eigen) (z : Q) (ξ : Grad Q) : H →L[ℝ] Rows :=
  ((fderiv ℝ (forcing b) z) -
    (ContinuousLinearMap.apply ℝ Rows ξ).comp (fderiv ℝ (operator b) z)).comp
    (Frame.embed (Fin 2) State)

variable {b : Eigen} {z : Q} {q : Chart} {x : Point}

private theorem leading_general {E F G V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → F} {T : E → G →L[ℝ] F} {u : E}
    (hf : ContDiffAt ℝ ∞ f u) (ht : ContDiffAt ℝ ∞ T u)
    (v : G) (L : V →L[ℝ] E) :
    ContDiffAt ℝ ∞ (fun p : E × G =>
      ((fderiv ℝ f p.1) - (ContinuousLinearMap.apply ℝ F p.2).comp
        (fderiv ℝ T p.1)).comp L) (u,v) := by
  let app : G →L[ℝ] (G →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F
  have ha : ContDiff ℝ ∞ app := ContinuousLinearMap.contDiff (𝕜 := ℝ)
    (E := G) (F := (G →L[ℝ] F) →L[ℝ] F) app
  have h₁ := hf.fderiv_right (m := ∞) (by simp)
  have h₂ := ht.fderiv_right (m := ∞) (by simp)
  exact ((h₁.comp (u,v) contDiffAt_id.fst).sub
    ((ha.contDiffAt.comp (u,v) contDiffAt_id.snd).clm_comp
      (h₂.comp (u,v) contDiffAt_id.fst))).clm_comp contDiffAt_const

theorem leading_smooth (h : (symbols b).RegularAt z) (ξ : Grad Q) :
    ContDiffAt ℝ ∞ (fun p : Q × Grad Q => leading b p.1 p.2) (z,ξ) := by
  exact leading_general (forcing_smooth h) (op_smooth h) ξ (Frame.embed (Fin 2) State)

/-- The linear terms in the corrected energy agree with the derivative
of the full rows. This identity also holds at J=0. -/
theorem leading_frozen (h : (symbols b).RegularAt z) (ξ : Grad Q) (u : H) :
    fine (leading b z ξ u) =
      StripNorm.Frozen.linear (symbols b) none normalIndex sideIndex (z,ξ) u := by
  let v : Q := Frame.embed (Fin 2) State u
  let T := operator b
  let F := forcing b
  have hf := (HasD.eval ((forcing_smooth h).differentiableAt (by simp)) v).linear fine
  have ht := (HasD.eval ((op_smooth h).differentiableAt (by simp)) v).linear
    (ContinuousLinearMap.apply ℝ Rows ξ)
  have hp : HasD (z,ξ) (v,0)
      (StripNorm.Frozen.principal (symbols b) none normalIndex sideIndex)
      (fine (fderiv ℝ T z v ξ)) := by
    have hh : HasD (z,ξ) (v,0) (fun p : Q × Grad Q => (p.1,ξ)) (v,0) := by
      have hh₁ : HasD (z,ξ) (v,0) (fun p : Q × Grad Q => p.1) v :=
        ⟨differentiableAt_fst, by rw [PressureRows.D, fderiv_fst]; rfl⟩
      exact hh₁.prod (HasD.const _ _ ξ)
    have hs := StripNorm.Frozen.principal_smooth (w := (z,ξ)) h none normalIndex sideIndex
    have hm := (HasD.eval (hs.differentiableAt (by simp)) (v,0)).comp
      (f := fun p : Q × Grad Q => (p.1,ξ)) (z := (z,ξ)) hh
    have hl : HasD z v (fun s => fine (T s ξ)) (fine (fderiv ℝ T z v ξ)) := ht.linear fine
    have hg := hl.comp (f := fun p : Q × Grad Q => p.1) (z := (z,ξ)) (a := (v,0))
      ⟨differentiableAt_fst, by rw [PressureRows.D, fderiv_fst]; rfl⟩
    exact (HasD.eval (hs.differentiableAt (by simp)) (v,0)).change (hm.unique hg)
  rw [StripNorm.Frozen.linear_formula h]
  change fine (fderiv ℝ F z v - fderiv ℝ T z v ξ) = _
  rw [map_sub]
  exact congrArg₂ (· - ·) hf.value.symm hp.value.symm

def exceptional (p : ℕ) (s : ℝ) (v : State) : Rows :=
  (0,(((p:ℝ) * s) • v,0,0),0)

theorem time_derivative (h : Smooth q x) (w : Q) :
    step none (operator q.e ∘ state q) x (Pi.single none w) =
      (0, (step none q.J x • w.2.2.1,0,0),0) := by
  let e : Point := Cartesian.e none
  have ht := (HasD.eval (((op_smooth h.regular).comp x h.packed).differentiableAt
      (by simp)) e).linear (ContinuousLinearMap.apply ℝ Rows (Pi.single none w))
  have hj := HasD.eval (h.valid.J_D e).diff e
  have hv := hj.smul (HasD.const x e w.2.2.1)
  rw [smul_zero, add_zero] at hv
  have hp := (HasD.const x e w.2.1.1).prod
    ((hv.prod (HasD.const x e ((0:PressureRows.Bundle),w.2.1.2))).prod
    (HasD.const x e ((0:State),w.2.2.2,w.2.1.2)))
  exact (ht.congr (Eventually.of_forall fun y => time_column q.e (state q y) w)).unique hp

theorem time_exact (h : Smooth q x) (α : Word) :
    timeHit α (operator q.e) (state q) x =
      exceptional (α.count none) (step none q.J x) (field q α x).v := by
  rw [timeHit, time_derivative h]
  simp only [exceptional, mul_smul, Nat.cast_smul_eq_nsmul, Prod.smul_mk, smul_zero]
  rfl


/-- In this increment the V and W entries vanish identically. -/
def geometric (q : Chart) (α : Word) (x : Point) : Q :=
  let v := jet α (state q) x
  (v.1,v.2.1,0)

def top (q : Chart) (α : Word) (x : Point) : Rows :=
  leading q.e (state q x) (gradient (state q) x) (jet α (state q) x).2.2

def minor (q : Chart) (α : Word) (x : Point) : Rows :=
  linear (operator q.e) (forcing q.e) (state q) x (geometric q α x)

/-- The remainder is given independently by the product and chain
rules. It contains top geometric derivatives, the spatial singleton
terms, and products with derivative orders strictly below |α|. -/
def remainder (q : Chart) (α : Word) (x : Point) : Rows :=
  minor q α x + rest α (operator q.e) (forcing q.e) (state q) x

theorem linear_parts (q : Chart) (α : Word) (x : Point) :
    linear (operator q.e) (forcing q.e) (state q) x (jet α (state q) x) =
      top q α x + minor q α x := by
  have he : jet α (state q) x = Frame.embed (Fin 2) State (jet α (state q) x).2.2 +
      geometric q α x := by
    simp [geometric, Frame.embed_apply, Prod.mk_add_mk]
  conv_lhs => rw [he, map_add]
  rfl

namespace Smooth
variable (h : Smooth q x)
include h

/-- At order one there is no independent singleton correction. -/
theorem one (i : Index) :
    source q [i] x = extract (top q [i] x + minor q [i] x) := by
  rw [source, first h.packed (op_smooth h.regular) (forcing_smooth h.regular),
    ← linear_parts]
  rfl

theorem high {α : Word} (hn : 2 ≤ α.length) :
    source q α x =
      extract (-exceptional (α.count none) (step none q.J x) (field q α x).v +
        top q α x + remainder q α x) := by
  rw [source, split h.packed (op_smooth h.regular) (forcing_smooth h.regular) hn,
    linear_parts, time_exact h, remainder]
  congr 1
  abel

theorem frozen (α : Word) :
    pieces (fine (top q α x)) =
      StripNorm.Frozen.pieces (symbols q.e) none normalIndex sideIndex
        (state q x,gradient (state q) x) (field q α x) := by
  rw [top, leading_frozen h.regular]
  rfl

theorem split_corrected {α : Word} (hn : 2 ≤ α.length) :
    Coupling.Split (source q α x) (field q α x) (α.count none : ℝ) (step none q.J x)
      (StripNorm.Frozen.pieces (symbols q.e) none normalIndex sideIndex
        (state q x,gradient (state q) x) (field q α x))
      (pieces (fine (remainder q α x))) := by
  rw [h.high hn, ← h.frozen]
  constructor
  · change -(((α.count none : ℝ) * step none q.J x) • (field q α x).v) + _ + _ = _
    rw [neg_mul, neg_smul]
    rfl
  · intro i
    change -(0:State) + (top q α x).2.1.2.1 i + _ = _
    rw [neg_zero, zero_add]
    rfl
  · intro i
    change -(0:ℝ) + (top q α x).2.1.2.2 i + _ = _
    rw [neg_zero, zero_add]
    rfl

end Smooth

end MHDFourCusp.MHD.PressureWord
end
