import MHDFourCusp.GeneralInitial
import MHDFourCusp.GeneralInitialBounds

/-!
# Uniform smallness after a fixed spatial dilation

The initial constant magnetic field need not be the reference state.
Only positive derivatives enter the dilation cost. The full field
itself is measured from its own background.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open CartesianEnergy (SmallData frozen spatialAxis cylinderJet)
open scoped ContDiff

variable {N P : ℕ} {ε : ℝ} {ξ : Space → State}

theorem perturbation_word (he : 0 < ε) (hs : SmallData N P ε ξ)
    (hξ : ContDiff ℝ ∞ ξ) (hp : GraphStep.Periods ξ) (α : List (Fin 3))
    (ha : α.length+3 ≤ N) (x : Space) : ‖cylinderJet α ξ x‖ ≤ 8*ε^P := by
  let R := fun _ : ℝ => (0:ℝ)
  have hR : ContDiff ℝ ∞ R := contDiff_const
  have hv : ContDiff ℝ ∞ (frozen ξ) := hξ.comp (Cartesian.spaceProj 2).contDiff
  have ht := CartesianEnergy.frozen_periodic hp
  have hx : CartesianEnergy.initial (frozen ξ) = ξ :=
    funext (CartesianEnergy.frozen_initial _)
  have hd := CartesianEnergy.initial_density hR ht (fun _ _ => hv.contDiffAt) N
  rw [hx] at hd
  have hi := hs.1
  rw [← hd] at hi
  have hu := CartesianEnergy.initial_sup hR ht (fun _ _ => hv.contDiffAt) hi ha α.get x
  have hj := CartesianEnergy.initial_jet (W := frozen ξ) hR (fun _ => hv.contDiffAt) α
  rw [CartesianEnergy.initial_zero,hx] at hj
  rw [CartesianEnergy.spaceJet,List.ofFn_get,CartesianEnergy.energy,hd] at hu
  rw [hj]
  apply le_of_sq_le_sq _ (by positivity)
  refine hu.trans ((mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0:ℝ) ≤ 64)).trans ?_)
  rw [Nat.mul_comm 2 P,pow_mul]
  exact le_of_eq (by ring)

theorem perturbation_derivative (he : 0 < ε) (hs : SmallData N P ε ξ)
    (hξ : ContDiff ℝ ∞ ξ) (hp : GraphStep.Periods ξ) (n : ℕ)
    (hn : n+3 ≤ N) (x : Space) :
    ‖iteratedFDeriv ℝ n ξ x‖ ≤ (3:ℝ)^n*(8*ε^P) := by
  classical
  let A := iteratedFDeriv ℝ n ξ x
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have heq (i : Fin n) : (∑ j : Fin 3, v i j • spatialAxis j) = v i := by
    ext j
    simp [spatialAxis,Finset.sum_apply,Pi.single_apply,eq_comm]
  have expand : A v = ∑ u : Fin n → Fin 3, (∏ i, v i (u i)) • A (spatialAxis ∘ u) := by
    conv_lhs => rw [show v = (fun i => ∑ j : Fin 3, v i j • spatialAxis j) from
      funext (fun i => (heq i).symm)]
    change A.toMultilinearMap (fun i => ∑ j : Fin 3, v i j • spatialAxis j) = _
    rw [A.toMultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro u _
    exact A.toMultilinearMap.map_smul_univ (fun i => v i (u i)) (spatialAxis ∘ u)
  rw [expand]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n → Fin 3, (∏ i, ‖v i‖) * (8*ε^P) := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_smul,norm_prod]
      refine mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => norm_le_pi_norm (v i) (u i))) ?_ (norm_nonneg _) (by positivity)
      rw [← Chain.mixed_unpack spatialAxis u hξ]
      exact perturbation_word he hs hξ hp _ (by rw [Chain.length_unpack]; exact hn) x
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring

theorem longitudinal_norm {φ : ℝ → State} (h : PlaneProfile φ) (n : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y : Space => φ (y 0)) x‖ ≤ ‖iteratedDeriv n φ (x 0)‖ := by
  let π : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hπ : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]; exact norm_le_pi_norm y 0
  change ‖iteratedFDeriv ℝ n (φ ∘ π) x‖ ≤ _
  rw [π.iteratedFDeriv_comp_right (contDiff_infty.mp h.1 n) _ le_rfl,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hπ)

theorem datum_derivative {φ : ℝ → State} {C : ℝ} (h : PlaneProfile φ)
    (b : ℝ) (he : ε ∈ Ioc (0:ℝ) 1) (hP : 1 ≤ P) (hs : SmallData N P ε ξ)
    (hξ : ContDiff ℝ ∞ ξ) (hp : GraphStep.Periods ξ) (n : ℕ)
    (hn : n+3 ≤ N) (hn₀ : 1 ≤ n) (x : Space) (hC : ‖iteratedDeriv n φ (x 0)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (datum b φ ε ξ) x‖ ≤ ε*(C+3^n*8) := by
  let f := fun y : Space => φ (y 0)
  have sf : ContDiff ℝ ∞ f :=
    h.1.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff
  have cs := (contDiff_infty.mp sf n).contDiffAt (x := x)
  have ss : ContDiffAt ℝ n (fun y => ε • f y) x := contDiffAt_const.smul cs
  change ‖iteratedFDeriv ℝ n (fun y => (background b + ε • f y) + ξ y) x‖ ≤ _
  rw [iteratedFDeriv_add_apply' (contDiffAt_const.add ss) (contDiff_infty.mp hξ n).contDiffAt,
    iteratedFDeriv_add_apply' contDiffAt_const ss,iteratedFDeriv_const_of_ne (by omega : n ≠ 0),
    Pi.zero_apply,zero_add,iteratedFDeriv_const_smul_apply' cs]
  apply (norm_add_le _ _).trans
  refine (add_le_add (norm_smul_le ε (iteratedFDeriv ℝ n f x)) le_rfl).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos he.1]
  have hpow : ε^P ≤ ε := pow_le_of_le_one he.1.le he.2 (by omega)
  have bound : ‖iteratedFDeriv ℝ n f x‖ ≤ C := (longitudinal_norm h n x).trans hC
  have small := (perturbation_derivative he.1 hs hξ hp n hn x).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 8))
      (by positivity))
  exact (add_le_add (mul_le_mul_of_nonneg_left bound he.1.le) small).trans_eq (by ring)

/-- The constant paid for a dilation is independent of the scale.
In particular the scale can tend to infinity with vanishing amplitude. -/
theorem dilated_data {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {φ : I → ℝ → State} {D η : ℝ}
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) (m : ℕ) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ σ ≥ (1:ℝ), ∀ ε ∈ Ioc (0:ℝ) 1, σ^m*ε < δ →
    ∀ (p : I) (b : ℝ) (N P : ℕ), m+3 ≤ N → 1 ≤ P →
      ∀ ξ : Space → State, ContDiff ℝ ∞ ξ → GraphStep.Periods ξ → SmallData N P ε ξ →
      ∀ x, dist (datum b (φ p) ε ξ x) (background b) < η ∧
        ∀ n, 1 ≤ n → n ≤ m → σ^n*‖iteratedFDeriv ℝ n (datum b (φ p) ε ξ) x‖ < η := by
  obtain ⟨C,hC,hc⟩ := ((eventually_ge_atTop (0:ℝ)).and ((profile_jets h hf).bound hs m)).exists
  have hc' : 0 < C+3^m*8 := by positivity
  refine ⟨η/(C+3^m*8),div_pos hη hc',?_⟩
  intro σ hσ ε he low p b N P hN hP ξ hξ hp hmass x
  have fee : σ^m*(ε*(C+3^m*8)) < η := by
    rw [← mul_assoc]
    exact (lt_div_iff₀ hc').mp low
  have size : ε*(C+8) < η := by
    refine lt_of_le_of_lt ?_ fee
    have three := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := m)
    have le : C+8 ≤ C+3^m*8 := by linarith only [three]
    exact (mul_le_mul_of_nonneg_left le he.1.le).trans
      (le_mul_of_one_le_left (mul_nonneg he.1.le hc'.le) (one_le_pow₀ hσ))
  have init (y) : ‖φ p y‖ ≤ C := by simpa only [iteratedDeriv_zero] using hc 0 (Nat.zero_le _) p y
  refine ⟨(datum_bound init b (by omega) hP he.1 he.2 hmass hξ hp x).trans_lt size,?_⟩
  intro n hn hn'
  have lim := datum_derivative (h p) b he hP hmass hξ hp n (by omega) hn x (hc n hn' p _)
  apply lt_of_le_of_lt _ fee
  exact mul_le_mul (pow_le_pow_right₀ hσ hn') (lim.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hn') (by norm_num))) he.1.le))
    (norm_nonneg _) (pow_nonneg (zero_le_one.trans hσ) _)

/-- The dilation is fixed before choosing an amplitude, uniformly in
the compact profile family and in all higher Sobolev exponents. -/
theorem slab_data {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {φ : I → ℝ → State} {D σ η : ℝ}
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) (m : ℕ) (hσ : 1 ≤ σ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (p : I) (b : ℝ) (N P : ℕ), m+3 ≤ N → 1 ≤ P →
      ∀ ξ : Space → State, ContDiff ℝ ∞ ξ → GraphStep.Periods ξ → SmallData N P ε ξ →
      ∀ x, dist (datum b (φ p) ε ξ x) (background b) < η ∧
        ∀ n, 1 ≤ n → n ≤ m → σ^n*‖iteratedFDeriv ℝ n (datum b (φ p) ε ξ) x‖ < η := by
  obtain ⟨δ,hδ,bound⟩ := dilated_data h hf hs m hη
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), σ^m*ε < δ :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa using hδ)
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,Ioc_mem_nhdsGT zero_lt_one] with ε low he
  exact bound σ hσ ε he low

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.perturbation_derivative
#print axioms MHDFourCusp.MHD.General.datum_derivative
#print axioms MHDFourCusp.MHD.General.dilated_data
#print axioms MHDFourCusp.MHD.General.slab_data
