import MHDFourCusp.GeneralInitialBounds

/-!
# Initial jet estimates for a single physical development

The smallness threshold is fixed over the whole parameter family before
any solution, graph or label is chosen. The only trace hypothesis is the
original physical state at time zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Wall (mhd spatial)
open scoped ContDiff

private theorem jet_estimate {ε S a b c M : ℝ} (he : 0 < ε) (hs : ε ≤ 1)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M)
    (hh : S = ε*a + ε^2*b + ε^3*c) :
    |S| ≤ 3*M*ε ∧ |S-ε*a| ≤ 3*M*ε^2 ∧ |S-ε*a-ε^2*b| ≤ 3*M*ε^3 := by
  have hh₁ : |ε*a| ≤ ε*M := by
    rw [abs_mul,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left ha he.le
  have hh₂ : |ε^2*b| ≤ ε^2*M := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  have hh₃ : |ε^3*c| ≤ ε^3*M := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ε^3)]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hm := (abs_nonneg a).trans ha
  have hg : ε^3 * M ≤ ε^2 * M := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one he.le hs (by decide : 2 ≤ 3)) hm
  have hq : ε^2 * M ≤ ε * M := mul_le_mul_of_nonneg_right
    (by rw [sq]; exact mul_le_of_le_one_right he.le hs) hm
  rw [hh,add_assoc,add_sub_cancel_left,add_sub_cancel_left]
  have ht := abs_add_le (ε^2*b) (ε^3*c)
  have hu := abs_add_le (ε*a) (ε^2*b + ε^3*c)
  have hz := abs_nonneg (ε^3*c)
  refine ⟨?_,?_,?_⟩ <;> linarith only [ht,hu,hh₁,hh₂,hh₃,hg,hq,hz]

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {b : A → ℝ} {φ : A → ℝ → State} {D : ℝ}

theorem initial_start (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hs : ∀ p x, D < |x| → φ p x = 0) (N : ℕ) :
    ∃ M > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p T U K,
      PlaneRays.Background T U (b p) K → (∀ x, 0 < T x) →
      (∀ x, U (0,x) = data (b p) (φ p) ε x) →
      (∀ x, ‖U (0,x) - background (b p)‖ ≤ M*ε) ∧
      ∀ i m, m ≤ N → ∀ x,
        let a := iteratedDeriv m (deriv (projection (b p) (φ p) i)) x
        let a₂ := iteratedDeriv m (initialShift (b p) (φ p) i) x
        let S := spatial mhd i m U (0,x)
        |a| ≤ M ∧ |S| ≤ M*ε ∧ |S-ε*a| ≤ M*ε^2 ∧ |S-ε*a-ε^2*a₂| ≤ M*ε^3 ∧
          (D < |x| → S = 0) := by
  obtain ⟨M,hM,hh⟩ := initial_bounds hb hc h hf hs N
  refine ⟨3*M,by positivity,?_⟩
  filter_upwards [hh,Ioo_mem_nhdsGT zero_lt_one] with ε he hε
  intro p T U K hg ht h₀
  obtain ⟨hφ,hz,hj⟩ := he p
  have hM' : M ≤ 3*M := by linarith only [hM]
  constructor
  · intro x
    rw [h₀,data,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hε.1,mul_comm ε]
    exact mul_le_mul_of_nonneg_right ((hφ x).trans hM') hε.1.le
  intro i m hm x
  obtain ⟨ha,hd,hr⟩ := hj i m hm x
  have heq := spatial_expansion (h p) (hb p) hg ht h₀ (fun s h₁ x => (hz s h₁ x).1) i m x
  obtain ⟨h₁,h₂,h₃⟩ := jet_estimate hε.1 hε.2.le ha hd hr heq
  exact ⟨ha.trans hM',h₁,h₂,h₃,spatial_zero (h p) hg ht h₀ (hs p) i m⟩

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.initial_start
