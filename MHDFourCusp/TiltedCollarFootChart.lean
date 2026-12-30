import MHDFourCusp.TiltedCollarIncoming
import MHDFourCusp.TiltedCollarFootprint

/-!
# Entrance words on the fundamental cell pay the spatial footprint

Only positive-order position words are used.  Restriction to a time
slice costs no factor, and the lift of the bounds across the cell seams
uses a common period for the graph and the physical field.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse
open Cusp Set Filter Topology
open PressureRows (Chart Axis dy label)
open Divergence (dt)
open scoped ContDiff
local notation "S" => Strip.Point 2
local notation "τ" => (2*Real.pi)
local notation "e₀" => (Pi.single 0 1 : Strip.Point 2)

variable {q : Chart} {s R c A B ε : ℝ} {N : ℕ} {y : S}

/-- These are pointwise hypotheses on a single cell, with the two
ordinary Cartesian word bounds taken before any inversion. -/
structure ChartSample (q : Chart) (s c A B ε : ℝ) (N : ℕ) (y : S) : Prop where
  reg : Smooth q (atLabel s y)
  floor : c*(y 0)^2 ≤ q.J (atLabel s y)
  close : ‖q.U (atLabel s y) - MHD.rest‖ ≤ B*ε
  packed : ∀ α : Word, α.length ≤ N → ‖jet α (state q) (atLabel s y)‖ ≤ A
  position : ∀ α : Word, α.length ≤ N+1 → 0 < α.length → |jet α q.Φ (atLabel s y)| ≤ A

private theorem normal_derivative (sm : ContDiffAt ℝ ∞ q.Φ (atLabel s y)) :
    fderiv ℝ (q.Φ ∘ atLabel s) y e₀ = q.J (atLabel s y) := by
  have shift : HasFDerivAt (atLabel s) (Cartesian.spatial 2) y :=
    (Cartesian.spatial 2).hasFDerivAt.const_add (s • dt)
  rw [((sm.differentiableAt (by simp)).hasFDerivAt.comp y shift).fderiv,
    ContinuousLinearMap.comp_apply,Cartesian.spatial_single]
  rfl

private theorem time_inclusion (s : ℝ) : ContDiff ℝ ∞ (atLabel s) :=
  contDiff_const.add (Cartesian.spatial 2).contDiff

/-- The estimate only uses smoothness at the single spacetime sample. -/
theorem slice_norm_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : ContDiffAt ℝ ∞ f (atLabel s y)) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (f ∘ atLabel s) y‖ ≤ ‖iteratedFDeriv ℝ j f (atLabel s y)‖ := by
  let L := Cartesian.spatial 2
  let g := fun x : Point => f (s • dt + x)
  have hg : ContDiffAt ℝ ∞ g (L y) :=
    hf.comp (L y) (f := fun x => s • dt+x) (contDiffAt_const.add contDiffAt_id)
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one ?_
    intro z
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
    intro i
    cases i with
    | none => simpa only [L,Cartesian.spatial_none,norm_zero] using norm_nonneg z
    | some i => exact norm_le_pi_norm z i
  let V := _root_.interior {x | ContDiffAt ℝ j g x}
  have op : IsOpen V := isOpen_interior
  have mem : L y ∈ V := mem_interior_iff_mem_nhds.mpr
    ((hg.of_le (show (j : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).eventually (by simp))
  have reg : ContDiffOn ℝ j g V := fun x hx =>
    (show ContDiffAt ℝ j g x from interior_subset hx).contDiffWithinAt
  have pre := op.preimage L.continuous
  have hm : y ∈ L ⁻¹' V := mem
  have eq := L.iteratedFDerivWithin_comp_right reg op.uniqueDiffOn pre.uniqueDiffOn
    mem (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j pre hm,iteratedFDerivWithin_of_isOpen j op mem] at eq
  change ‖iteratedFDeriv ℝ j (g ∘ L) y‖ ≤ _
  rw [eq]
  simp only [g,iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hL j)

private structure Restricted (q : Chart) (s c A B ε : ℝ) (N : ℕ) (y : S) : Prop where
  smooth : ContDiffAt ℝ ∞ (q.Φ ∘ atLabel s) y
  floor : c*(y 0)^2 ≤ fderiv ℝ (q.Φ ∘ atLabel s) y e₀
  position : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j (q.Φ ∘ atLabel s) y‖ ≤ A
  regular : ContDiffAt ℝ ∞ (q.U ∘ atLabel s) y
  value : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j (q.U ∘ atLabel s) y‖ ≤ A
  close : ‖(q.U ∘ atLabel s) y - MHD.rest‖ ≤ B*ε

private theorem restrict_sample (hA : 0 ≤ A) (h : ChartSample q s c A B ε N y) :
    Restricted q s c (4^N*A) B ε N y := by
  have price (j : ℕ) (hj : j ≤ N) : 4^j*A ≤ 4^N*A :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hA
  refine ⟨h.reg.graph.comp y (time_inclusion s).contDiffAt,?_,?_,
    h.reg.U.comp y (time_inclusion s).contDiffAt,?_,h.close⟩
  · rw [normal_derivative h.reg.graph]
    exact h.floor
  · intro j hj hn
    refine (slice_norm_le h.reg.graph j).trans
      ((iterated_norm_of_cartesian_words hA h.reg.graph j ?_).trans (price j hn))
    intro α eq
    rw [Real.norm_eq_abs]
    exact h.position α (by omega) (by omega)
  · intro j _ hn
    refine (slice_norm_le h.reg.U j).trans
      ((iterated_norm_of_cartesian_words hA h.reg.U j ?_).trans (price j hn))
    intro α eq
    have proj : jet α q.U (atLabel s y) = (jet α (state q) (atLabel s y)).1 :=
      jet_linear h.reg.packed (ContinuousLinearMap.fst ℝ State _) α
    rw [proj]
    exact (norm_fst_le _).trans (h.packed α (eq.trans_le hn))

private theorem restrict_lift (hA : 0 ≤ A)
    (perΦ : ∀ j : Axis, Function.Periodic q.Φ (τ • dy j))
    (perU : ∀ j : Axis, Function.Periodic q.u (τ • dy j))
    (core : ∀ z : S, |z 0| < R → (∀ j : Fin 2, z j.succ ∈ Icc 0 τ) →
      ChartSample q s c A B ε N z) (z : S) (hz : |z 0| < R) :
    Restricted q s c (4^N*A) B ε N z := by
  obtain ⟨v,hv,cell,move⟩ := fundamental_shift z
  have h := restrict_sample hA (core (z+v) (by simpa only [Pi.add_apply,hv,add_zero]) cell)
  have pp : Function.Periodic (q.Φ ∘ atLabel s) v := by
    intro x
    rw [Function.comp_apply,label_translate,move q.Φ perΦ]
    rfl
  have pu : Function.Periodic (q.U ∘ atLabel s) v := by
    intro x
    simp only [Function.comp_apply,Chart.U,label_translate,shift_graph (move q.Φ perΦ) hv,
      move q.u perU (q.graph (atLabel s x))]
  refine ⟨periodic_smooth pp h.smooth,?_,?_,periodic_smooth pu h.regular,?_,?_⟩
  · have b := h.floor
    rw [Pi.add_apply,hv,add_zero,← fderiv_comp_add_right v,funext pp] at b
    exact b
  · intro j hj hn
    have b := h.position j hj hn
    rwa [← iteratedFDeriv_comp_add_right,funext pp] at b
  · intro j hj hn
    have b := h.value j hj hn
    rwa [← iteratedFDeriv_comp_add_right,funext pu] at b
  · have b := h.close
    rwa [pu z] at b

/-- A single-cell estimate gives the full data on the transversely
unrestricted strip.  The physical datum is the old Cartesian field
itself, not an arbitrarily chosen inverse or extension. -/
theorem chart_foot_data (hA : 0 ≤ A)
    (perΦ : ∀ j : Axis, Function.Periodic q.Φ (τ • dy j))
    (perU : ∀ j : Axis, Function.Periodic q.u (τ • dy j))
    (core : ∀ z : S, |z 0| < R → (∀ j : Fin 2, z j.succ ∈ Icc 0 τ) →
      ChartSample q s c A B ε N z) :
    FootData (q.Φ ∘ atLabel s) (q.U ∘ atLabel s) (q.u ∘ atLabel s) MHD.rest R c (4^N*A) B ε N := by
  have h := restrict_lift hA perΦ perU core
  refine ⟨fun z hz => (h z hz).smooth,fun z hz => (h z hz).floor,
    fun z hz => (h z hz).position,fun z hz => (h z hz).regular,
    fun z hz => (h z hz).value,fun z hz => (h z hz).close,?_⟩
  intro z _
  have l : label (atLabel s z) = z 0 := by
    rw [atLabel,map_add,map_smul,PressureRows.label_t,smul_zero,zero_add]
    rfl
  have eq : q.graph (atLabel s z) = atLabel s (imagePoint (q.Φ ∘ atLabel s) z) := by
    rw [Chart.graph,l,imagePoint]
    simp only [atLabel,Function.comp_apply,map_add,map_smul,Cartesian.spatial_single,← add_assoc]
    rfl
  exact congrArg q.u eq

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.slice_norm_le
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.chart_foot_data
