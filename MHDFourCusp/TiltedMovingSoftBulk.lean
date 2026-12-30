import MHDFourCusp.TiltedMovingSoftAux
import MHDFourCusp.TiltedMovingSoftRows
import MHDFourCusp.TiltedMovingSoftMass
import MHDFourCusp.TiltedMovingSoftEnergy

/-!
# The complete interior term is paid by the next derivative level
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open Higher (base level rate level_mem lower upper from_previous)
variable {k : Cut} {b : RowBounds} {x : Point}
  {m w v ε M L c P A B K C H R D Γ Y E r : ℝ} {N n : ℕ}

def AuxAt (k : Cut) (x : Point) (m w ε Y : ℝ) : Prop :=
  k.valueWork w x + k.absoluteGeom w x ≤
    Y*ε^5 * spatialLoss m * (plainSize k.q k.F ε k.N w x)^2

theorem Core.plain_bulk (h : k.Core x m ε M L c P A B K C)
    (a : k.BackgroundData x ε c M L A P H R D)
    (hd : (k.row b x m ε M L P A).Regular) (hg : k.Germs x)
    (hΓ : normalClockSize k.t k.g k.N x ≤ Γ)
    (hw : w ∈ Ioc 0 1) (hmw : m ≤ w) (low : k.LowAt x w ε b.low)
    (hC : k.coefficientBudget b M L P ≤ C) (hv : v ≤ 0)
    (aux : k.AuxAt x m w ε Y) (len : k.N = n+1) :
    k.lowerBulk n w v x + k.gains w x/4 ≤
      (k.plainRowCost b ε c P A B K H Γ + Y*ε^5) *
        (spatialLoss m * (plainSize k.q k.F ε k.N w x)^2) := by
  have h₁ := h.point.signed_le n hw.1 hv
  rw [← len] at h₁
  have h₂ := h.plain_rows a hd hg hΓ hw hmw low hC
  have h₃ := (h.reduced_aux hg hw.1).trans aux
  refine le_trans (add_le_add_right h₁ (k.gains w x/4)) ?_
  rw [add_right_comm]
  refine (add_le_add h₂ h₃).trans_eq ?_
  ring

theorem Core.from_next (h : k.Core x m ε M L c P A B K C)
    (a : k.BackgroundData x ε c M L A P H R D)
    (hd : (k.row b x m ε M L P A).Regular) (hg : k.Germs x)
    (hΓ : normalClockSize k.t k.g k.N x ≤ Γ)
    (hn : 0 < n) (hN : n+1 ≤ N) (len : k.N = n+1)
    (hr : m ≤ r) (hr₁ : r ≤ 1) (hv : v ≤ 0)
    (hC : k.coefficientBudget b M L P ≤ C)
    (fee : k.plainRowCost b ε c P A B K H Γ + Y*ε^5 ≤ E) (hE : 0 ≤ E) :
    let u := Higher.base (Higher.level N n) r m
    let p := Higher.base (Higher.level N (n+1)) r m
    k.LowAt x u ε b.low → k.AuxAt x m u ε Y →
    k.lowerBulk n u v x ≤
      E * (Higher.rate (Higher.level N n) r m * plainDensity k.q k.F ε (n+1) p x) := by
  intro u p low aux
  have hm : 0 < m := hd.lower
  have hlevel := level_mem hn (by omega : n ≤ N)
  have le : m ≤ u := Higher.lower hlevel.2 hm hr
  have hu : u ∈ Ioc (0:ℝ) 1 := ⟨hm.trans_le le,(Higher.upper hlevel.1.le hm hr).trans hr₁⟩
  have pos : 0 ≤ k.gains u x := add_nonneg (h.plain_gains u).1 (h.plain_gains u).2
  refine ((le_add_of_nonneg_right (div_nonneg pos (by norm_num))).trans
    (h.plain_bulk a hd hg hΓ hu le low hC hv aux len)).trans ?_
  refine mul_le_mul fee ?_ (mul_nonneg (Real.rpow_nonneg hm.le _) (sq_nonneg _)) hE
  rw [len,spatialLoss,neg_div]
  exact from_previous hn hN hm hr hr₁ le_rfl (hm.le.trans hd.min)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.plain_bulk
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.from_next
