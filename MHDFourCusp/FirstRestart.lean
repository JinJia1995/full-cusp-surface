import MHDFourCusp.ReachRoof

/-!
# Continuation controlled by a regular reference

The restart estimate needs regularity, a finite horizon and the actual
comparison on the chosen roof. It does not need any other plane cusp to
lie on that roof. The first complete slice uses this version, with all
three properties obtained from the horizontal plane solution.

The energy argument follows RestartRegion, RestartEnergy, RestartBound
and RestartSeed. Keep the tail of the unperturbed physical solution
separate from the cutoff of the three-dimensional perturbation.
-/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 9300
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

theorem tail_of_regular (hr : Roof ε T R) (hp : 0 < ε) (h : Regular T U ε) (upper : ∀ y, T y < horizon/ε)
    (ht : θ ∈ Icc (0:ℝ) 1) {p : Point} (hy : Closed R θ p)
    (hz : 1+2*(horizon/ε) < |axis p|) : planeLift U p = rest := by
  have he := hp
  have hb := hr.below he ht hy
  apply regular_tail h hb
  have hl := hb.2.trans (upper _)
  change 1+2*(planeProj p).1 ≤ |axis p|
  linarith only [hl,hz]

theorem attained_of_regular (v : Prefix R θ g V) (hr : Roof ε T R)
    (hp : 0 < ε) (h : Regular T U ε) (upper : ∀ y, T y < horizon/ε) (N : ℕ) :
    Attained N R θ V (planeLift U) := by
  have he := hp
  have hs : under R θ (fun z => ContDiffAt ℝ ∞ (V-planeLift U) z) :=
    fun t ht y hy => v.smooth.contDiffAt.sub
      (ref_smooth he h hr.toInterior v.time t ht y hy)
  refine ⟨v.time,fun _ _ _ _ => v.smooth.contDiffAt,
    fun t ht y _ => v.solves _ (hr.toRegion.closed ht y),v.periodic,
    modulus_of_jets N hr.toRegion hs ?_⟩
  obtain ⟨d,hd⟩ := v.tail
  obtain ⟨B,hb⟩ := hr.horizontal_tail v.time (max d (1+2*(horizon/ε)))
  refine ⟨B,?_⟩
  intro t ht z _ hz k α
  rw [axis_push,axis_event] at hz
  have hx := hb t ht z hz
  rw [push_event]
  apply horizontal_zero _ _ α
  · exact hx.mono fun y hy => v.smooth.contDiffAt.sub
      (extracted h (hr.below he v.time hy.1)).1
  · filter_upwards [hx] with y hy
    have hy' := max_lt_iff.mp hy.2
    rw [Pi.sub_apply,hd _ hy.1 (by rw [axis_event]; exact hy'.1),
      tail_of_regular hr hp h upper v.time hy.1 (by rw [axis_event]; exact hy'.2),sub_self]

theorem ref_majorant (hp : 0 < ε) (h : Regular T U ε) (upper : ∀ y, T y < horizon/ε) (he : ε ≤ 1)
    (g : Reference N ε B m L n T U τ x) (hr : Roof ε T R) :
    ∃ f : Space → ℝ, IntegrableOn f cylinder ∧ ∀ s ∈ Icc (0:ℝ) 1, ∀ z ∈ cylinder,
      ∀ k ≤ N, ∀ α : Word k, square R s (spaceJet α (planeLift U - fun _ => rest)) z ≤ f z := by
  obtain ⟨A,hA⟩ := hr.horizontal_tail (right_mem_Icc.mpr zero_le_one) (1+2*(horizon/ε))
  let M := max (L*ε) (L*(ε^(102*(N+1)))⁻¹)
  let f := (cell A).indicator (fun _ => M^2)
  have hi : IntegrableOn f cylinder := by
    have hc : IntegrableOn (fun _ => M^2) (cell A) := continuousOn_const.integrableOn_Icc
    exact ((integrable_indicator_iff measurableSet_Icc).mpr hc).integrableOn
  refine ⟨f,hi,?_⟩
  intro s hs z hz k hk α
  rw [square]
  by_cases hx : |z 0| ≤ A
  · rw [show f z = M^2 from indicator_of_mem (mem_cell.mpr ⟨hx,hz⟩) _]
    apply pow_le_pow_left₀ (norm_nonneg _)
    cases k with
    | zero =>
      rw [spaceJet_zero,Pi.sub_apply]
      exact (g.state _ (hr.below hp (right_mem_Icc.mpr zero_le_one)
        (hr.toRegion.closed hs z))).trans (le_max_left _ _)
    | succ k =>
      rw [spaceJet_sub_background α (by omega)]
      exact (ref_jets hp he g h hr.toInterior
        (right_mem_Icc.mpr zero_le_one) s hs z hz _ (by omega) α).trans (le_max_right _ _)
  · have hb := hA s hs z (lt_of_not_ge hx)
    have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
    rw [push_event,horizontal_zero (W := planeLift U - fun _ => rest)
      (hb.mono fun _ hy => (extracted h
        (hr.below hp ht hy.1)).1.sub contDiffAt_const)
      (hb.mono fun y hy => by rw [Pi.sub_apply,tail_of_regular hr hp h upper ht hy.1
        (by rw [axis_event]; exact hy.2),sub_self]) α,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem restart_energy (hN : 6 ≤ N) (hp : 0 < ε) (h : Regular T U ε)
    (hr : Roof ε T R) (hv : ContDiff ℝ ∞ V) (hs : s ∈ Icc (0:ℝ) 1)
    {f : Space → ℝ} (hi : IntegrableOn f cylinder)
    (hg : ∀ z ∈ cylinder, ∀ k ≤ N, ∀ α : Word k,
      square R s (spaceJet α (planeLift U - fun _ => rest)) z ≤ f z)
    (hw : IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder)
    (hb : energy R s (raw N (V-planeLift U)) ≤ B) :
    Six.PhysicalEnergy R s V (2*(B+∫ z in cylinder, f z)) := by
  have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have aux {k} (hk : k ≤ N) (α : Word k) :
      IntegrableOn (square R s (spaceJet α (V - fun _ => rest))) cylinder ∧
      normSq R s (spaceJet α (V - fun _ => rest)) ≤ 2*(B+∫ z in cylinder, f z) := by
    have hf : ContinuousOn (square R s (spaceJet α (V - fun _ => rest))) cylinder :=
      ((restrictGraph_spaceJet_smooth (s := s) hr.smooth_all
        (fun _ => hv.contDiffAt.sub contDiffAt_const) α).continuous.norm.pow 2).continuousOn
    have hh := (hw.add hi).const_mul (2:ℝ)
    have he (z) (hz : z ∈ cylinder) :=
      ref_smooth hp h hr.toInterior ht s hs z hz
    have hl (z) (hz : z ∈ cylinder) :
        square R s (spaceJet α (V - fun _ => rest)) z ≤
          2*(squares R s (raw N (V-planeLift U)) z + f z) := by
      refine le_trans (two_squares ?_) (mul_le_mul_of_nonneg_left
        (add_le_add (raw_square hk α (V-planeLift U) (push R (event s z))) (hg z hz _ hk α))
        zero_le_two)
      simp only [spaceJet,JetEstimate.jet_sub hv.contDiffAt (he z hz),
        JetEstimate.jet_sub hv.contDiffAt contDiffAt_const,JetEstimate.jet_sub (he z hz) contDiffAt_const]
      abel
    obtain ⟨hi',hb'⟩ := squeeze hf (fun _ _ => sq_nonneg _) hh hl
    refine ⟨hi',hb'.trans ?_⟩
    simp only [Pi.add_apply,integral_const_mul,integral_add hw hi]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hb _) zero_le_two
  constructor
  · simpa only [spaceJet_zero] using aux (Nat.zero_le N) (fun _ => 0)
  · intro k hk hu α
    simpa only [spaceJet_sub_background α hk] using aux (hu.trans hN) α

theorem restart_bound (hN : 6 ≤ N) (hp : 0 < ε) (h : Regular T U ε) (upper : ∀ y, T y < horizon/ε)
    (hr : Roof ε T R) (he : ε ≤ 1) (hK : Metric.closedBall rest c ⊆ Ω)
    (hc : ε^q/2+L*ε ≤ c) (ref : Reference N ε B m L n T U τ x)
    (est : ComparisonFromData N q ε F p P T U) (small : SmallData N P ε ξ) :
    ∃ b > (0:ℝ), RestartBound (Metric.closedBall rest c) b R (datum ε ξ) := by
  have cmp {s V} (v : Prefix R s (datum ε ξ) V) :=
    est hr.toInterior hr.smooth_all (attained_of_regular v hr hp h upper N)
      (show Perturbed ε V ξ from v.initial) small
  have state {s V} (v : Prefix R s (datum ε ξ) V) (z) (hz : Closed R s z) :
      V z ∈ Metric.closedBall rest c := by
    obtain ⟨u,hu,heq⟩ := hr.parameter hz
    have ht := (cmp v).2 u hu 0 (by omega) (fun _ => 0) (Cartesian.spaceProj 2 z)
    rw [spaceJet_zero,heq,Pi.sub_apply] at ht
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub (V z) (planeLift U z) rest).trans
      ((add_le_add ht (ref.state _ (hr.below hp v.time hz))).trans hc)
  obtain ⟨A,hA⟩ := hr.flat_deriv
  obtain ⟨f,hi,hf⟩ := ref_majorant hp h upper he ref hr
  obtain ⟨b,hb,hs⟩ := GraphStep.uniform_six (isCompact_closedBall rest c) hK
    (ε^q/2+L*(ε^(102*(N+1)))⁻¹)
    (2*(F*(ε^p)⁻¹*datumEnergy N ξ+∫ z in cylinder, f z)) hr.smooth_all hr.slope hA
  refine ⟨b,hb,state,?_⟩
  intro s V v
  have ht := right_mem_Icc.mpr v.time.1
  have hw := (cmp v).1 s ht
  refine hs v.time (fun _ => v.smooth.contDiffAt)
    (fun z _ => v.solves _ (hr.toRegion.closed ht z))
    (fun z => state v _ (hr.toRegion.closed ht z)) ?_
    (restart_energy hN hp h hr v.smooth v.time hi (hf s v.time) hw.1 hw.2)
  intro z hz k _ hk α
  have hd := (cmp v).2 s ht k (by omega) α z
  have hj := ref_jets hp he ref h hr.toInterior v.time s ht z hz
    k (by omega) α
  have hf' := ref_smooth hp h hr.toInterior v.time s ht z hz
  have hed : spaceJet α V (push R (event s z)) =
      spaceJet α (V-planeLift U) (push R (event s z)) +
      spaceJet α (planeLift U) (push R (event s z)) := by
    rw [spaceJet,spaceJet,spaceJet,JetEstimate.jet_sub v.smooth.contDiffAt hf',sub_add_cancel]
  rw [hed]
  exact (norm_add_le _ _).trans (add_le_add hd hj)

theorem initial_control (hN : 6 ≤ N) (hp : 0 < ε) (h : Regular T U ε) (upper : ∀ y, T y < horizon/ε)
    (hr : Roof ε T R) (he : ε ≤ 1) (ref : Reference N ε B m L n T U τ x)
    (loc : Localized ξ) (small : SmallData N P ε ξ) :
    (∀ z, ‖datum ε ξ z - rest‖ ≤ 8*ε^P + L*ε) ∧
      ∃ A : ℝ, GraphStep.Six (datum ε ξ - fun _ => rest) A := by
  let V := frozen (datum ε ξ)
  have hv : ContDiff ℝ ∞ V := (loc.datum_smooth ε).comp (Cartesian.spaceProj 2).contDiff
  have per : periodic V := frozen_periodic (loc.datum_periods ε)
  have init : Perturbed ε V ξ := frozen_initial _
  have eq := init.initial_eq h
  have ht := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hz := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hw (z) (hy : z ∈ cylinder) :
      ContDiffAt ℝ ∞ (V-planeLift U) (push R (event 0 z)) :=
    hv.contDiffAt.sub (ref_smooth hp h hr.toInterior ht 0 hz z hy)
  have de := initial_density hr.smooth_all (per.sub (plane_periodic U)) hw N
  rw [eq] at de
  have hi : IntegrableOn (squares R 0 (raw N (V-planeLift U))) cylinder := de.symm ▸ small.1
  have hb : energy R 0 (raw N (V-planeLift U)) ≤ ε^(2*P) := by
    rw [energy,de]; exact small.2
  constructor
  · intro z
    have hx := initial_sup hr.smooth_all (per.sub (plane_periodic U)) hw hi
      (by omega : 0+3 ≤ N) (fun _ => 0) z
    rw [spaceJet_zero,Pi.sub_apply] at hx
    let y := push R (event 0 z)
    have ha : ‖V y - planeLift U y‖ ≤ 8*ε^P := by
      apply le_of_sq_le_sq _ (by positivity)
      refine hx.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 64)).trans ?_)
      rw [Nat.mul_comm 2 P,pow_mul]; exact le_of_eq (by ring)
    have hy : V y = datum ε ξ z := by
      dsimp [y,V]
      rw [push_event,zero_mul,frozen_initial]
    rw [← hy]
    exact (norm_sub_le_norm_sub_add_norm_sub (V y) (planeLift U y) rest).trans
      (add_le_add ha (ref.state _ (hr.below hp ht (hr.toRegion.closed hz z))))
  · obtain ⟨f,hf,hm⟩ := ref_majorant hp h upper he ref hr
    have hi' := physical_initial hr.smooth_all hv (restart_energy hN hp h hr hv hz hf (hm 0 hz) hi hb)
    have h₀ : initial V = datum ε ξ := funext (frozen_initial _)
    rw [h₀] at hi'
    exact ⟨_,hi'⟩

theorem reach_roof (hN : 6 ≤ N) (hp : 0 < ε) (h : Regular T U ε) (upper : ∀ y, T y < horizon/ε)
    (hr : Roof ε T R) (he : ε ≤ 1) (safe : GraphStep.Safe (Metric.closedBall rest c))
    (hc : ε^q/2+L*ε ≤ c) (hc' : 8*ε^P+L*ε ≤ c)
    (ref : Reference N ε B m L n T U τ x) (est : ComparisonFromData N q ε F p P T U)
    (loc : Localized ξ) (small : SmallData N P ε ξ) :
    ∃ V, Prefix R 1 (datum ε ξ) V ∧ (∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) ∧
      (∀ s ∈ Icc (0:ℝ) 1, IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder ∧
        energy R s (raw N (V-planeLift U)) ≤ F*(ε^p)⁻¹*datumEnergy N ξ) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ k, k+3 ≤ N → ∀ α : Word k, ∀ z,
        ‖spaceJet α (V-planeLift U) (push R (event s z))‖ ≤ ε^q/2 := by
  obtain ⟨h₀,A,hA⟩ := initial_control hN hp h upper hr he ref loc small
  obtain ⟨θ,hθ,seed⟩ := start_roof hr (isCompact_closedBall rest c) safe
    (loc.datum_smooth ε) (loc.datum_periods ε) (loc.datum_tail ε)
    (fun z => by rw [Metric.mem_closedBall,dist_eq_norm]; exact (h₀ z).trans hc') hA
  obtain ⟨b,hb,H⟩ := restart_bound hN hp h upper hr he (fun _ hx => (safe _ hx).1) hc ref est small
  obtain ⟨V,v⟩ := H.finish hr (isCompact_closedBall rest c) safe hb.le hθ seed
  exact ⟨V,v,H.values v,est hr.toInterior hr.smooth_all (attained_of_regular v hr hp h upper N)
    (show Perturbed ε V ξ from v.initial) small⟩

end MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.reach_roof
