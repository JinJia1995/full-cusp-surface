import MHDFourCusp.GeneralRoof

/-!
# Time ordering at fixed data and uniformly across positive gaps

The assertion compares any two perturbed times within the stated
expansion errors. This allows the two times to be evaluated at different
angles. Equal leading times are decided by the finite correction when
its gap is positive.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Localization

def Earlier (d e : Profile) : Prop :=
  e.k < d.k ∨ (d.k = e.k ∧ d.σ < e.σ)

def EarlierBy (d e : Profile) (γ : ℝ) : Prop :=
  e.k+γ ≤ d.k ∨ (d.k = e.k ∧ d.σ+γ ≤ e.σ)

def Compares (d e : Profile) (C ε : ℝ) : Prop :=
  ∀ u v, |u-d.time ε| ≤ C*ε → |v-e.time ε| ≤ C*ε → u < v

theorem time_difference (d e : Profile) : (d.k-e.k)*d.τ*e.τ = e.τ-d.τ := by
  calc
    _ = d.τ*d.k*e.τ - e.τ*e.k*d.τ := by ring
    _ = _ := by rw [d.normalized,e.normalized,one_mul,one_mul]

theorem compare_times {d e : Profile} {ε γ C : ℝ}
    (he : 0 < ε) (hh : EarlierBy d e γ)
    (first : ε*(d.σ-e.σ+2*C*ε) < γ*d.τ*e.τ) (second : 2*C*ε < γ) :
    Compares d e C ε := by
  have gap : d.time ε+2*C*ε < e.time ε := by
    rcases hh with h|⟨h,h'⟩
    · have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_sub_iff_add_le'.mpr h) d.minimum.time_pos.le) e.minimum.time_pos.le
      rw [time_difference] at le
      have lt : d.σ-e.σ+2*C*ε < (e.τ-d.τ)/ε :=
        (lt_div_iff₀' he).mpr (first.trans_le le)
      rw [sub_div] at lt
      unfold Profile.time
      linarith only [lt]
    have eq := time_difference d e
    rw [h,sub_self,zero_mul,zero_mul] at eq
    have times := sub_eq_zero.mp eq.symm
    unfold Profile.time
    rw [times]
    linarith only [second,h']
  intro u v hu hv
  linarith only [gap,(abs_le.mp hu).2,(abs_le.mp hv).1]

theorem order_uniform {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (d : P → Family → Profile) (ht : ∀ i, Continuous fun p => (d p i).τ)
    (hs : ∀ i, Continuous fun p => (d p i).σ) (C : ℝ) {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j p, EarlierBy (d p i) (d p j) γ →
      Compares (d p i) (d p j) C ε := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have costs : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p,
      ε*((d p i).σ-(d p j).σ+2*C*ε) < γ*(d p i).τ*(d p j).τ := by
    refine uniform_lt
      (continuous_fst.mul ((((hs i).sub (hs j)).comp continuous_snd).add
        (continuous_const.mul continuous_fst)))
      (((continuous_const.mul (ht i)).mul (ht j)).comp continuous_snd) ?_
    intro p
    simp only [zero_mul]
    exact mul_pos (mul_pos hg (d p i).minimum.time_pos) (d p j).minimum.time_pos
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), 2*C*ε < γ :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simpa using hg)
  filter_upwards [costs,small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with ε cost price he p lt
  exact compare_times he lt (cost p) price

theorem order_fixed (d : Family → Profile) (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i j, Earlier (d i) (d j) → Compares (d i) (d j) C ε := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases h : Earlier (d i) (d j)
  · have price : ∃ γ > (0:ℝ), EarlierBy (d i) (d j) γ := by
      rcases h with lt|⟨eq,lt⟩
      · exact ⟨_,sub_pos.mpr lt,Or.inl (by linarith only [lt])⟩
      exact ⟨_,sub_pos.mpr lt,Or.inr ⟨eq,(by linarith only [lt])⟩⟩
    obtain ⟨γ,hg,gap⟩ := price
    have ord := order_uniform (fun _ : Unit => d) (fun _ => continuous_const)
      (fun _ => continuous_const) C hg
    exact ord.mono fun _ small _ => small i j () gap
  exact Eventually.of_forall fun _ lt => (h lt).elim

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.time_difference
#print axioms MHDFourCusp.MHD.General.compare_times
#print axioms MHDFourCusp.MHD.General.order_uniform
#print axioms MHDFourCusp.MHD.General.order_fixed
