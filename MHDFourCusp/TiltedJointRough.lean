import MHDFourCusp.TiltedJointLocalWork
import MHDFourCusp.TiltedColumnScale
import MHDFourCusp.EntranceFineTests

/-!
# The two terms carrying a factor J

The same normalized rows occur in the geometric equation. Each factor
of the bilinear test can use one square root of J. In particular the
rough term pays only the shift in the differentiated row.
-/
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open PressureRows (Axis)
open PressureEnergy (Graph Errors Coeff)
open Recovery.Product
open StripNorm (topWords)
open LowerMaterial (apply_le scalar_le)
open SmallBracket (pair)

def rowNorm (ε : ℝ) (e : Errors) := ‖scaleRows 1 ε (assemble e)‖

theorem projection {b : Coeff} {ε P : ℝ} (e : Errors) (i : Axis)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hp : 0 ≤ P) (hV : ‖b.V‖ ≤ P*ε^2) :
    ‖b.ehat e i‖ ≤ (1+P)*rowNorm ε e := by
  let r := scaleRows 1 ε (assemble e)
  have ht : ‖r.2.2.2‖ ≤ rowNorm ε e :=
    (norm_snd_le r.2.2).trans ((norm_snd_le r.2).trans (norm_snd_le r))
  have hw := (norm_le_pi_norm r.2.2.2.1 i).trans ((norm_fst_le r.2.2.2).trans ht)
  have hk := (norm_le_pi_norm r.2.2.2.2 i).trans ((norm_snd_le r.2.2.2).trans ht)
  change ‖(1:ℝ) • e.w i‖ ≤ _ at hw
  change ‖ε * e.k i‖ ≤ _ at hk
  rw [one_smul] at hw
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos he] at hk
  have hv := hV.trans (mul_le_mul_of_nonneg_left
    (pow_le_of_le_one he.le he₁ (by decide : 2 ≠ 0)) hp)
  have hkv := scalar_le (le_refl |e.k i|) hv
  refine (norm_sub_le_of_le hw hkv).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hk hp]

variable (k : Cut)

def err (α : Word) (x : Point) :=
  StripNorm.rowError (Top.c k.q (k.F x)) (Graph.diff (k.W α) (k.F x))

def roughWork (α : Word) (x : Point) :=
  let b := Top.c k.q (k.F x)
  let A₀ := Top.A k.q (k.F x)
  let e := k.err α x
  k.g x * (2*A₀ (k.Z α x) (Coupling.roughZ b e) +
    ∑ i, 2*A₀ (k.Y α x i) (Coupling.roughB b e i))

def roughCost (A P B : ℝ) := B*(4*A*P*(1+P)+4*A*(1+P))

variable {k} {x : Point} {m ε M L c P A B K C : ℝ}

theorem pair_weight {m J X Y U V p s : ℝ} (hm : 0 < m) (hj : 0 ≤ J)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (h₁ : m ^ p * (Real.sqrt J*X) ≤ U)
    (h₂ : m ^ (p+s) * (Real.sqrt J*Y) ≤ V) :
    m ^ (2*p) * (J*X*Y) ≤ m ^ (-s) * (U*V) := by
  have ht := mul_le_mul h₁ h₂ (by positivity)
    ((mul_nonneg (Real.rpow_nonneg hm.le _) (mul_nonneg (Real.sqrt_nonneg _) hx)).trans h₁)
  apply (le_trans _ (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hm.le _)))
  have hs : m ^ (-s) * (m ^ p * m ^ (p+s)) = m ^ (2*p) := by
    rw [← Real.rpow_add hm,← Real.rpow_add hm]
    ring_nf
  apply le_of_eq
  calc
    _ = (m ^ (-s) * (m ^ p * m ^ (p+s))) * ((Real.sqrt J)^2*X*Y) := by
      rw [hs,Real.sq_sqrt hj]
    _ = _ := by ring

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem rough_vector (α : Word) :
    |k.roughWork α x| ≤ roughCost A P B *
      (k.q.J (k.F x) * k.radius α x * rowNorm ε (k.err α x)) := by
  let b := Top.c k.q (k.F x)
  let e := k.err α x
  let d := h.transport
  have a := d.coeff
  have hj : |b.J| ≤ b.J := (abs_of_pos h.point.valid.self_of_nhds.positive).le
  have hp := zero_le_one.trans a.one
  have ht := fun i => projection (b := b) e i d.positive d.small hp a.V
  have hy (i : Axis) : ‖Coupling.roughB b e i‖ ≤ b.J*((1+P)*rowNorm ε e) :=
    scalar_le hj (ht i)
  have hz : ‖Coupling.roughZ b e‖ ≤ b.J*(2*(P*((1+P)*rowNorm ε e))) :=
    scalar_le hj (pair fun i => apply_le (a.C i) (ht i))
  refine (h.two_tests α hz hy).trans_eq ?_
  change B * (2*(A*k.radius α x*(b.J*(2*(P*((1+P)*rowNorm ε e))))) +
    2*(2*(A*k.radius α x*(b.J*((1+P)*rowNorm ε e))))) =
    roughCost A P B * (b.J * k.radius α x * rowNorm ε e)
  unfold roughCost
  ring

theorem rough {R : ℝ} (hN : 0 < k.N) {α : Word} (hα : α ∈ topWords Index k.N)
    (hr : m ^ (power α + 3/10) * (Real.sqrt (k.q.J (k.F x)) *
      rowNorm ε (k.err α x)) ≤ R*k.packed ε m x) :
    m^(2*power α) * |k.roughWork α x| ≤
      (roughCost A P B * Real.sqrt (L*StripNorm.testedCost M L) * R) *
      m^(-(3:ℝ)/10) * (k.packed ε m x)^2 := by
  have d := h.transport
  have a := h.point
  have hp := zero_le_one.trans d.coeff.one
  have hA : 0 ≤ A := (norm_nonneg (Top.A k.q (k.F x))).trans d.metric
  have hB := d.bound.nonneg
  have hR : 0 ≤ roughCost A P B := by unfold roughCost; positivity
  have hl := StripNorm.mem_topWords.mp hα
  obtain ⟨e,S,hq,ht,hs⟩ := h.test
  have ht₀ : m ^ power α * (Real.sqrt (k.q.J (k.F x)) * k.radius α x) ≤
      Real.sqrt (L*StripNorm.testedCost M L) * k.packed ε m x :=
    entrance_fine_test_norm k.q k.t k.d₀ k.g x α k.N m d.weight d.positive hq ht hs
      (by omega) hl a.clock a.spacing a.valid a.inverse a.smooth
  have hw := pair_weight (s := (3:ℝ)/10) d.weight a.valid.self_of_nhds.positive.le
    (show 0 ≤ k.radius α x from norm_nonneg _) (show 0 ≤ rowNorm ε (k.err α x) from norm_nonneg _)
    ht₀ hr
  rw [neg_div]
  refine (mul_le_mul_of_nonneg_left (h.rough_vector α)
    (Real.rpow_nonneg d.weight.le _)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hw hR).trans_eq (by ring)

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.rough
