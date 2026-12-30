import MHDFourCusp.HighPhysicalEquation
import MHDFourCusp.HigherReference

/-!
# Spatial comparison and the reference bounds in physical coordinates

A word of length k costs at most ε⁻¹⁰²ᵏ on the unscaled reference.
The factor rᵏ = ε²⁰⁶ᵏ more than compensates this cost. For the
difference we retain the full gain of the spatial comparison.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Set Topology
open MHD MHD.PressureWord
open MHD.PressureRows (label db)
open Regional
open scoped ContDiff

variable {i : Family} {ρ L B : ℝ}

open CartesianEnergy (interior_point jet_le_iterated planeLift_le_iterated)
open CartesianEnergy.JetEstimate (jet_sub spatial_word)

variable {n : ℕ} {M R m : ℝ}

def RawBound (n : ℕ) (M : ℝ) (c : Sample i ρ L B) :=
  ∀ α : Word, α.length ≤ n+1 →
    ‖jet α c.d.sol c.z‖ ≤ M * (c.ε^(102*α.length))⁻¹

theorem raw_bound {l : ℕ} (c : Sample i ρ L B)
    (hg : RegularCost.Reference n c.ε R m M l c.T c.U c.τ c.x) : RawBound n M c := by
  obtain ⟨_,hz,he⟩ := c.h.inside c.h.time c.w c.time c.g.size.2 c.label.le c.y
  have hb : PlaneFlow.Below (RegularCost.lowered c.T (c.ε^50/2)) (planeProj c.z) := hz
  have h : c.d.sol =ᶠ[𝓝 c.z] planeLift c.U := he
  intro α hα
  have hd := hg.derivatives _ le_rfl _ hb _ hα
  have hp := planeLift_le_iterated α.length c.h.ready.formation.regular (interior_point c.pos hb)
  rw [(jet_congr h α).eq_of_nhds]
  exact (jet_le_iterated α (c.plane.1.congr_of_eventuallyEq h.symm)).trans (hp.trans hd)

theorem raw_uniform (n : ℕ) (i : Family) (ρ L B r₀ : ℝ) (hr : 0 < r₀) :
    ∃ M > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ c : Sample i ρ L B,
      c.ε = ε → c.r = r₀ → RawBound n M c := by
  obtain ⟨R,m,M,l,_,_,hM,hg⟩ := RegularCost.regular_reference n hr
  refine ⟨M,hM,?_⟩
  filter_upwards [hg] with ε he c hc hcr
  subst ε
  rw [← hcr] at he
  exact raw_bound c (he c.h.ready)

theorem right_bound (c : Sample i ρ L B)
    (h : RawBound n M c) (α : Word) (hα : α.length ≤ n+1) :
    ‖jet α (rightField c) 0‖ ≤ M := by
  have hp := pow_pos c.pos (102*α.length)
  have hr : radius c.ε ^ α.length ≤ c.ε^(102*α.length) := by
    rw [radius,← pow_mul]
    exact pow_le_pow_of_le_one c.pos.le c.small (by omega)
  rw [rightField,jet_physical c.plane.1,norm_smul,Real.norm_eq_abs,
    abs_of_pos (pow_pos (show 0 < radius c.ε from pow_pos c.pos 206) _)]
  exact (mul_le_mul hr (h α hα) (norm_nonneg _) hp.le).trans_eq
    (by rw [mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one])

theorem spatial_gain (c : Sample i ρ L B) (hN : n+4 ≤ c.N)
    (α : Word) (hα : α.length ≤ n+1) (hs : none ∉ α) :
    ‖jet α (leftField c) 0 - jet α (rightField c) 0‖ ≤ c.ε^c.q := by
  obtain ⟨a,ha⟩ := spatial_word hs
  have hc := c.close.small α.length (by omega) a
  rw [CartesianEnergy.spaceJet,ha] at hc
  have hr : radius c.ε ^ α.length ≤ 1 :=
    pow_le_one₀ (pow_pos c.pos 206).le (pow_le_one₀ c.pos.le c.small)
  have hu : ContDiffAt ℝ ∞ c.u.sol c.z := c.close.smooth
  rw [leftField,rightField,jet_physical hu,jet_physical c.plane.1,
    ← smul_sub,← jet_sub hu c.plane.1,norm_smul,Real.norm_eq_abs,
    abs_of_pos (pow_pos (show 0 < radius c.ε from pow_pos c.pos 206) _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans
    (hc.trans (half_le_self (pow_pos c.pos _).le))

variable {I : Type} {c : I → Sample i ρ L B}

private theorem count_bound {κ : Type} [DecidableEq κ] {t : κ} {α : List κ}
    (h : α.count t ≤ 0) : t ∉ α :=
  List.count_eq_zero.mp (Nat.eq_zero_of_le_zero h)

theorem spatial_comparison (hM : 0 ≤ M) (h : ∀ k, RawBound n M (c k))
    (hN : ∀ k, n+4 ≤ (c k).N) :
    Compared (fun k => (c k).ε^(c k).q) n 0 (fun k => leftField (c k))
      (fun k => rightField (c k)) := by
  refine ⟨fun k => physical_smooth (c k).close.smooth _,
    fun k => physical_smooth (c k).plane.1 _,?_⟩
  intro α hα hs
  refine ⟨1+M,by positivity,?_⟩
  intro k
  have hp := right_bound (c k) (h k) α hα
  have hd := spatial_gain (c k) (hN k) α hα
    (count_bound hs)
  have h₁ := pow_le_one₀ (n := (c k).q) (c k).pos.le (c k).small
  refine ⟨hp.trans (le_add_of_nonneg_left zero_le_one),fun _ => ?_,?_⟩
  · have ht := norm_add_le (jet α (leftField (c k)) 0 - jet α (rightField (c k)) 0)
      (jet α (rightField (c k)) 0)
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add (hd.trans h₁) hp)
  · exact hd.trans ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _)
      (le_add_of_nonneg_right hM)))

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
