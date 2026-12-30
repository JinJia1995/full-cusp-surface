import MHDFourCusp.GeneralBackground
import MHDFourCusp.TiltedCollarLocal

/-!
# One local solution operator for the whole magnetic interval

The auxiliary pressure scale is fixed at 1/8. It pays for the offset of
the longitudinal magnetic background from the example. A first time
derivative estimate then keeps the solution near its *own* background.
Only the central half of the folded initial disk is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp Set Filter Topology
open PressureEnergy (Point Space)
open PressureWord (jet_linear)
open PressureWord.Top.Joint.Fiber (atLabel jet_sub_constant_of_pos)
open PressureWord.Top.Joint.Collar (Ready folded_budget foldedData central_trace projected
  instant space_axis)
open Divergence (Field SolvesAt dt)
open Terminal.EntranceCell (exterior_local_from_germs scaledField)
open scoped ContDiff

namespace Slab

theorem reference_zone : Metric.ball MHD.rest (1/2) ⊆ Ω := by
  intro v hv
  have hp := (PiLp.norm_apply_le (v-MHD.rest) MHD.p).trans_lt
    (show ‖v-MHD.rest‖ < 1/2 by rwa [← dist_eq_norm])
  rw [Real.norm_eq_abs,PiLp.sub_apply] at hp
  change 0 < v MHD.p
  have eq : MHD.rest MHD.p = 3/5 := by simp
  linarith only [(abs_lt.mp hp).1,eq]

theorem reference_offset {b : ℝ} (hb : b ∈ fields) :
    dist (background b) MHD.rest ≤ 1/16 := by
  have ub : b ≤ 17/16 := by
    nlinarith only [(mem_fields.mp hb).2.2]
  rw [dist_eq_norm,background,add_sub_cancel_left,norm_smul,
    EuclideanSpace.norm_single,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb.1)]
  linarith only [ub]

def SmallSlice (g : Space → State) (m : ℕ) (b r : ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ y, dist (g y) (background b) < min (r/2) (1/16) ∧
    ∀ n, 1 ≤ n → n ≤ m+6 → ‖iteratedFDeriv ℝ n g y‖ ≤ 1/8

theorem ready {g : Space → State} {m : ℕ} {b r : ℝ} (hb : b ∈ fields)
    (hg : SmallSlice g m b r) : Ready (m+6) 1 (1/8) 1 0 g := by
  intro z _ f
  have eq : f = fun y => (1/8 : ℝ)⁻¹ • (g y-MHD.rest) := by
    funext y
    simp [f,PressureWord.Top.Joint.Fiber.CollarInverse.normalized]
  have diff := hg.1.contDiffAt (x := z)
  rw [eq]
  refine ⟨contDiffAt_const.smul (diff.sub contDiffAt_const),?_⟩
  intro n hn
  have le : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have d := diff.of_le le
  rw [iteratedFDeriv_const_smul_apply' (d.sub contDiffAt_const)]
  refine (norm_smul_le (1/8:ℝ)⁻¹ (iteratedFDeriv ℝ n (fun y => g y - MHD.rest) z)).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < (1/8:ℝ)⁻¹),
    inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 1/8),mul_one]
  by_cases h : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero,← dist_eq_norm]
    have small := (lt_min_iff.mp (hg.2 z).1).2
    exact (dist_triangle _ (background b) _).trans
      ((add_le_add small.le (reference_offset hb)).trans_eq (by norm_num))
  simp only [sub_eq_add_neg]
  rw [iteratedFDeriv_add_apply' d contDiffAt_const,iteratedFDeriv_const_of_ne h,
    Pi.zero_apply,add_zero]
  exact (hg.2 z).2 n (by omega) hn

theorem unit_word {v : Field} (hv : ContDiff ℝ ∞ v) {p : Point}
    {α : PressureWord.Word} (ha : 1 ≤ α.length) {C : ℝ}
    (h : ‖PressureWord.jet α (scaledField (1/8) v) p‖ ≤ C) : ‖PressureWord.jet α v p‖ ≤ C := by
  let L := (1/8 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ State
  have eq := jet_linear (x := p) (hv.contDiffAt.sub (contDiffAt_const (c := MHD.rest))) L α
  rw [jet_sub_constant_of_pos v MHD.rest α ha] at eq
  change ‖PressureWord.jet α (fun z => L (v z-MHD.rest)) p‖ ≤ C at h
  rw [eq] at h
  change ‖(1/8:ℝ)⁻¹ • PressureWord.jet α v p‖ ≤ C at h
  rw [norm_smul,Real.norm_eq_abs] at h
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ |(1/8:ℝ)⁻¹|)).trans h

/-- Output on a disk where the folded trace is exactly the given one. -/
structure UnitPatch (g : Space → State) (b r ρ C : ℝ) (m : ℕ) (v : Field) : Prop where
  smooth : ContDiff ℝ ∞ v
  trace : ∀ p, Cartesian.time 2 p = 0 → ‖Cartesian.spaceProj 2 p‖ < 1/2 →
    v p = g (Cartesian.spaceProj 2 p)
  live : ∀ p, Cartesian.time 2 p ∈ Ico 0 ρ → ‖Cartesian.spaceProj 2 p‖ < 1/2 →
    v p ∈ Metric.ball (background b) r ∧ SolvesAt v p ∧
      ∀ α : PressureWord.Word, 1 ≤ α.length → α.length ≤ m → ‖PressureWord.jet α v p‖ ≤ C

private theorem time_drift {v : Field} (hv : ContDiff ℝ ∞ v)
    {C t : ℝ} (ht : 0 ≤ t) (x : Space)
    (fee : ∀ s ∈ Icc 0 t, ‖PressureWord.jet [none] v (atLabel s x)‖ ≤ C) :
    dist (v (atLabel t x)) (v (atLabel 0 x)) ≤ C*t := by
  have der (s : ℝ) : HasDerivAt (fun u => v (atLabel u x)) (PressureWord.jet [none] v (atLabel s x)) s := by
    have hd : HasDerivAt (fun u => atLabel u x) dt s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const dt).add_const (Cartesian.spatial 2 x)
    exact (hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd
  have h := (convex_Icc (𝕜 := ℝ) (0:ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (der s).differentiableAt) (C := C)
    (fun s hs => by rw [(der s).deriv]; exact fee s hs)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht] at h
  rw [dist_eq_norm]
  exact h

theorem unit_patch (m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ b ∈ fields, ∀ g : Space → State,
      SmallSlice g m b r → ∃ v, UnitPatch g b r ρ C m v := by
  obtain ⟨H,hH,fold⟩ := folded_budget (by norm_num : (0:ℝ) ≤ 1) (m+6)
  obtain ⟨a,_,ha,τ,hτ,C,hC,solve⟩ := exterior_local_from_germs
    (by norm_num : (0:ℝ) ≤ 1) hH zero_lt_one (by norm_num) reference_zone m
  have he : (1/8:ℝ) ∈ Ioc 0 a := by rw [ha]; norm_num
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, C*t < r/2 :=
    ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using half_pos hr)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ,hρ,price⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 τ from Ioo_mem_nhdsGT hτ).and small).exists
  refine ⟨ρ,hρ.1,C,hC,?_⟩
  intro b hb g hg
  obtain ⟨sm,words,per,range⟩ := fold (1/8) 1 0 g (by norm_num) (ready hb hg)
  obtain ⟨v,hv,_,trace,live⟩ := solve (foldedData g 0 1) (1/8) 0 0 he
    (fun _ _ => sm.contDiffAt) (fun z _ => words z)
    (fun z _ => per 1 z) (fun z _ => per 2 z) (fun z _ => range z)
  have narrow (p : Point) (hp : ‖Cartesian.spaceProj 2 p‖ < 1/2) :
      |Cartesian.longitudinal 2 p-0| < 1 := by
    rw [sub_zero]
    exact (norm_le_pi_norm (Cartesian.spaceProj 2 p) 0).trans_lt (hp.trans (by norm_num))
  have init (p : Point) (ht : Cartesian.time 2 p = 0) (hp : ‖Cartesian.spaceProj 2 p‖ < 1/2) :
      v p = g (Cartesian.spaceProj 2 p) := by
    refine (trace p ht (narrow p hp)).trans ?_
    have h := central_trace (L := 1) (x := 0) (p := p) (by norm_num) g 0
      (by simpa using hp)
    have eq : atLabel 0 (0 : Space) = (0:Point) := by simp [atLabel]
    simpa only [PressureWord.Top.Joint.Collar.blow,eq,sub_zero,Nat.cast_one,one_smul] using h
  have solve' (p : Point) (ht : Cartesian.time 2 p ∈ Ico 0 ρ)
      (hp : ‖Cartesian.spaceProj 2 p‖ < 1/2) :
      SolvesAt v p ∧ ∀ α : PressureWord.Word, 1 ≤ α.length → α.length ≤ m → ‖PressureWord.jet α v p‖ ≤ C := by
    have h := live p ⟨by
      change |Cartesian.time 2 p - 0| < τ
      rw [sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans hρ.2,narrow p hp⟩
    exact ⟨h.2.1,fun α hα hlen => unit_word hv hα (h.2.2 α hlen)⟩
  refine ⟨v,hv,init,?_⟩
  intro p ht hp
  refine ⟨Metric.mem_ball.mpr ?_,solve' p ht hp⟩
  let x := Cartesian.spaceProj 2 p
  have drift := time_drift hv ht.1 x (C := C) (by
    intro s hs
    exact (solve' _ (by rw [instant]; exact ⟨hs.1,hs.2.trans_lt ht.2⟩)
      (by rw [PressureWord.Top.Joint.Collar.projected]; exact hp)).2 [none] (by decide) hm)
  have eq : atLabel (Cartesian.time 2 p) x = p := by
    funext j
    cases j <;> simp [atLabel,Divergence.dt,Cartesian.e,Cartesian.time,Cartesian.spaceProj,x]
  rw [eq,init _ (instant _ _) (by rw [PressureWord.Top.Joint.Collar.projected]; exact hp),PressureWord.Top.Joint.Collar.projected] at drift
  have bound := drift.trans_lt ((mul_le_mul_of_nonneg_left ht.2.le hC).trans_lt price)
  exact (dist_triangle _ (g x) _).trans_lt ((add_lt_add bound
    (lt_min_iff.mp (hg.2 x).1).1).trans_eq (add_halves r))

end Slab
end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Slab.unit_patch
