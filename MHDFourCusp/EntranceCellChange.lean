import MHDFourCusp.EntranceCellSpacetime

/-!
# Two pressure labels at one physical point

Let H be the old label plus the change of pressure at the old
physical anchor. Near the center of each sample the new pressure
state at H is obtained by reading the perturbed physical jet. This
is an equality of germs, so we can differentiate it before returning
to the new coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db dy HasD)
open MHD.CartesianEnergy (perturbedProblem)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
open MHD.PressureRows (D)
namespace Sample
variable (c : Sample i ρ L B)

local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => incoming i ρ L B
local notation "X" => PlaneEquations.Point
open MHD.Divergence (dx dt)
open MHD.CartesianEnergy (Word spaceJet appendWord)

open MHD.PressureWord (Q pack state)
open MHD.PressureRows (forward)

def f := chart c.u c.w ρ
def correction (z : Space 2) := row (denom i c.ε) (c.perturb (c.G z))
def H (z : Space 2) := z + c.correction z • db
def current (z : Space 2) := state c.f (c.H z)
def reference (z : Space 2) := planeState c.w (planeProj z)

theorem physical_eq : c.f.u =ᶠ[𝓝 (c.G c.p)] c.u.sol := by
  rw [G_point]
  exact physical_germ c.u c.close.inside
    (c.h.inside c.h.time c.w c.time c.g.size.2 c.label.le c.y).1

theorem graph : c.f.graph c.target = c.G c.p := by
  rw [G_point]
  exact graph_eq c.hs c.hl c.y c.g

theorem to_new : ∀ᶠ z in 𝓝 c.p, forward c.f.u c.f.e.ℓ c.w.origin (c.G z) = c.H z := by
  have hr : c.f.e.ℓ = row (denom i c.ε) := signed i c.pos
  filter_upwards [c.time_D.diff.continuousAt.tendsto.eventually c.physical_eq,
    c.near_proj,c.plane_value] with z hu hv hd
  have hn : row (denom i c.ε) (c.d.sol (c.G z)) - c.w.origin = PressureRows.label z := by
    rw [hd,Window.origin,← map_sub,c.w.normalization hv]
    rfl
  have hl : PressureRows.label (c.G z) = c.w.Φ (planeProj z) := by
    rw [G,map_add,map_smul,PressureRows.label_b,smul_eq_mul,mul_one,add_sub_cancel]
  rw [forward,hu,hr,hl,H,correction,perturb,Pi.sub_apply,map_sub]
  conv_lhs => lhs; rw [G]
  rw [add_assoc,← add_smul]
  congr 2
  linarith only [hn]

theorem H_center : c.H c.p = c.target := by
  have hu := c.physical_eq.eq_of_nhds
  have he : c.f.e.ℓ = c.t.e.ℓ := (signed i c.pos).trans c.t.branch.signed.symm
  rw [← c.to_new.self_of_nhds,forward,hu,he,G_point]
  exact (c.g.at_level c.hs c.hl c.y).2.1

theorem read_current : ∀ᶠ z in 𝓝 c.p,
    readJet i (c.anchor c.u.sol z) = convert c.ε (c.J z) (c.current z) := by
  have hh : c.f.Patch c.w.origin (c.G c.p) := by
    rw [← c.graph]
    exact c.gap.toPatch
  have ht := c.time_D.diff.continuousAt.tendsto
  filter_upwards [c.to_new,c.J_near,ht.eventually hh.nearby,
    ht.eventually c.physical_eq.eventuallyEq_nhds] with z hz hj hg hu
  have he : c.current z = pack (PressureRows.atJet (branch i c.ε)
      (jetAt c.u.sol (c.G z))) := by
    rw [current,state,← hz,hg.data_eq,jet_germ hu]
    rfl
  rw [he]
  exact read_at i c.pos hj _

theorem read_reference : ∀ᶠ z in 𝓝 c.p,
    readJet i (c.anchor c.d.sol z) = convert c.ε (c.J z) (c.reference z) := by
  have hc : ContinuousAt c.w.Z (planeProj c.p) := by
    rw [proj]
    exact (c.smooth c.w.smooth_Z).continuousAt
  have ht : ∀ᶠ z in 𝓝 c.p, dist (c.w.Z (planeProj z)) rest < (fixedSelection i).r :=
    ((hc.comp planeProj.continuous.continuousAt).dist continuousAt_const).eventually_lt
      continuousAt_const (by
        simp only [Function.comp_apply,proj,dist_eq_norm]
        exact c.accuracy.state.trans_lt c.flat)
  filter_upwards [c.near_proj,c.J_near,c.old_jet,ht] with z hv hj hz hh
  exact read_plane c.pos c.w hv hj hh hz

def change (z : Space 2) := (c.ε^106)⁻¹ •
  (convert c.ε (c.J z) (c.current z) - convert c.ε (c.J z) (c.reference z))

theorem along_change (k : PressureWord.Index) :
    Along 𝓕 p (e k) (change (i := i) (ρ := ρ) (L := L) (B := B)) := by
  apply (read_difference k).congr
  refine Eventually.of_forall fun c => ?_
  filter_upwards [c.read_current,c.read_reference] with z hz hw
  rw [hz,hw]
  rfl

def undo (z : Space 2) (v : Q) : Q :=
  (c.ε^106 • v.1,(c.ε^106 * c.J z * v.2.1.1,c.ε^106 • v.2.1.2),
    (c.ε^5 * (c.ε^102 * (c.J z)⁻¹)) • v.2.2)

theorem undo_eq {z : Space 2} (hj : 0 < c.J z) :
    c.reference z + c.undo z (c.change z) = c.current z := by
  have h₁ : c.ε^106 * c.J z * ((c.ε^106)⁻¹ *
      ((c.J z)⁻¹ * (c.current z).2.1.1 - (c.J z)⁻¹ * (c.reference z).2.1.1)) =
      (c.current z).2.1.1 - (c.reference z).2.1.1 := by
    rw [← mul_sub]
    field_simp [c.pos.ne',hj.ne']
  have h₂ : c.ε^5 * (c.ε^102 * (c.J z)⁻¹) * (c.ε^106)⁻¹ * (c.J z/c.ε) = 1 := by
    field_simp [c.pos.ne',hj.ne']
    ring
  rw [← eq_sub_iff_add_eq',undo,change,convert,convert]
  simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,h₁,
    smul_inv_smul₀ (pow_pos c.pos 106).ne']
  rw [← smul_sub,smul_smul,smul_smul,h₂,one_smul]
  rfl

theorem along_current (k : PressureWord.Index) :
    Along 𝓕 p (e k) (current (i := i) (ρ := ρ) (L := L) (B := B)) := by
  have hv := along_change (i := i) (ρ := ρ) (L := L) (B := B) k
  have hu := hv.linear (ContinuousLinearMap.fst ℝ _ _)
  have hw := hv.linear (ContinuousLinearMap.snd ℝ _ _)
  have hg := hw.linear (ContinuousLinearMap.fst ℝ _ _)
  have hj := hg.linear (ContinuousLinearMap.fst ℝ _ _)
  have hk := hg.linear (ContinuousLinearMap.snd ℝ _ _)
  have hr := hw.linear (ContinuousLinearMap.snd ℝ _ _)
  have ht : Along 𝓕 p (e k) (fun c : Σ₀ => fun z => c.undo z (c.change z)) :=
    ((Along.const (εpow 106)).smul hu).prod
      ((((Along.const (εpow 106)).mul (along_spacing _)).mul hj).prod
        ((Along.const (εpow 106)).smul hk) |>.prod
        (((Along.const (εpow 5)).mul (along_inverse _)).smul hr))
  apply ((along_reference _).add ht).congr
  exact Eventually.of_forall fun c => c.J_near.mono fun _ hz => c.undo_eq hz

end Sample

end MHDFourCusp.Terminal.EntranceCell
end
