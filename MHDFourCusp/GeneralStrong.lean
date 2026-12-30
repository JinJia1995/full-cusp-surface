import MHDFourCusp.GeneralPrincipal
import MHDFourCusp.GeneralDisplacement

/-!
# Closing the long-time strip estimates

Constants for the commuted equations come from one compact set K.
A coarse containing ball is used only to apply the strict induction
on a backward cone. The quantitative norm estimate follows from
physical transport and has the correct background b.
-/

set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Bootstrap StrongEstimate
open PlaneFlow (Below)
open PlaneRays (Profile X α)

variable {K : Set State} {N : ℕ} {I A δ G B L : ℝ}

theorem close_slice (hk : IsCompact K) (hz : K ⊆ zone) (co : Coeff K G)
    (hi : 0 ≤ I) (hl : 0 ≤ L) (ha : 0 < A) (hd : 0 < δ)
    (hb : baseline N I G L < B) :
    ∃ H r : ℝ, B ≤ H ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ n, 2 ≤ n → ∀ b φ T U τ,
      Slice T K U b φ N n τ I A δ ε →
      ∀ z, Below T z → τ ≤ z.1 → z.1-τ ≤ L/ε →
      Strict U (X U) (α U) N n r A B ε z ∧
      ‖U z - background b‖ ≤ stateCost G I B L A δ * ε ∧
      (∀ i, 0 < J (X U) (α U) i z) ∧
      (∀ i, |α U i z| ≤ A →
        |amp U (X U) (α U) i z - ε*deriv (projection b φ i) (α U i z)| ≤ (I+H*L)*ε^2) := by
  obtain ⟨r,hr⟩ := hk.isBounded.subset_ball rest
  obtain ⟨hwb,hvb,hjb⟩ := (show WeakEstimate.lead N I < B ∧ I < B ∧ Jlead G I L < B by
    simpa only [baseline,max_lt_iff] using hb)
  have hB := hi.trans hvb.le
  obtain ⟨H,hH,hu,hw⟩ := weak_step hk hz hi hwb hl ha hd
  obtain ⟨ev,evp,v⟩ := WeakEstimate.threshold hB hvb (I+H*L)
  obtain ⟨ej,ejp,j⟩ := WeakEstimate.threshold hB hjb (Jerror G I B H L)
  refine ⟨H,r,hH,?_⟩
  filter_upwards [hw,Ioo_mem_nhdsGT evp,Ioo_mem_nhdsGT ejp] with ε hweak hev hej
  intro n hn b φ T U τ s
  obtain ⟨hs,_,hv⟩ := v ε hev.1 hev.2
  have hj := (j ε hej.1 hej.2).2.2
  have sz : Size n I B H L ε := ⟨hn,hi,hB,hH,hl,hev.1,hs⟩
  have good (z) (hz' : Below T z) (ht : τ ≤ z.1) (hL : z.1-τ ≤ L/ε) :
      Strict U (X U) (α U) N n r A B ε z := by
    have below (y) (hy : y ∈ past τ z) : Below T y := hz'.cone_subset s.bg.slope hy.1
    refine strict_induction s.entry.time_pos.le ht (fun _ hy => s.regular (below _ hy)) ?_
    intro y hy early
    have hlen := (sub_le_sub_right hy.1.1.2 τ).trans hL
    obtain ⟨hout,hin⟩ := s.weak_at (below _ hy) hy.2 hlen early (hweak n) hn
    refine ⟨hr (s.bg.states _ (below _ hy)),hout,?_⟩
    intro i hi'
    obtain ⟨_,hamp,hJ⟩ := s.principal sz co hu (below _ hy) hy.2 hlen early hi'
    exact ⟨hJ.trans_lt hj,hamp.trans_lt (mul_lt_mul_of_pos_right hv hev.1),hin i hi'⟩
  intro z hz' ht hL
  have early : Earlier U N n τ r A B ε z := fun y hy _ =>
    good y (hz'.cone_subset s.bg.slope hy.1) hy.2 ((sub_le_sub_right hy.1.1.2 τ).trans hL)
  refine ⟨good z hz' ht hL,s.displacement sz co hz' ht hL early,?_,
    fun _ hi' => (s.principal sz co hu hz' ht hL early hi').1⟩
  intro i
  change 0 < Interaction.spacing (X U i) (z.1,α U i z)
  rw [s.bg.jacobian i hz']
  exact Real.exp_pos _

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.close_slice
