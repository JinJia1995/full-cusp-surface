import MHDFourCusp.TiltedCollarInverse
import FullCuspShear

/-!
# The normalized data in a shrinking Cartesian cylinder

A positive derivative of the entrance field retains at least one
factor ε⁴ after dilation, regardless of its order.  The undifferentiated
field is instead compared with a fixed constant.  All statements are
local: in particular the Cartesian field need not be smooth globally.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse
open Cusp Cusp.FullShear Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N n : ℕ} {x center : E} {base : F} {u f : E → F} {G : E → E}
  {ε σ A B K : ℝ}

private theorem order_le (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞)))

def fieldPrice (A K : ℝ) (N : ℕ) :=
  ∑ j ∈ Finset.range (N+1), (Fintype.card (OrderedFinpartition j) : ℝ)*(A*K^j)

theorem fieldPrice_nonneg (hA : 0 ≤ A) (hK : 0 ≤ K) (N : ℕ) : 0 ≤ fieldPrice A K N :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem gain (he : 0 < ε) (hn : 1 ≤ n) {q : ℝ}
    (h : q ≤ K / ε^(8*n-4)) : (ε^8)^n*q ≤ K*ε^4 := by
  have paid := (le_div_iff₀ (pow_pos he _)).mp h
  rw [← pow_mul,show 8*n = (8*n-4)+4 by omega,pow_add,mul_comm _ q,← mul_assoc]
  exact mul_le_mul_of_nonneg_right paid (pow_pos he 4).le

/-- Composition at the initial inverse. The factor ε⁴ occurs once
per block, so every positive order retains at least one such factor. -/
theorem field_comp (he : 0 < ε) (hu : ε ≤ 1) (hA : 0 ≤ A) (hK : 1 ≤ K)
    (hf : ContDiffAt ℝ ∞ f (G x)) (hG : ContDiffAt ℝ ∞ G x)
    (germ : u =ᶠ[𝓝 x] f ∘ G)
    (outer : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j f (G x)‖ ≤ A)
    (inner : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j G x‖ ≤ K/ε^(8*j-4)) :
    ContDiffAt ℝ ∞ u x ∧ ∀ j : ℕ, 1 ≤ j → j ≤ N →
      ‖iteratedFDeriv ℝ j u x‖ ≤ fieldPrice A K N / ε^(8*j-4) := by
  have hK₀ := zero_le_one.trans hK
  refine ⟨(hf.comp x hG).congr_of_eventuallyEq germ,?_⟩
  intro j hj hN
  rw [Localize.same_derivative germ j,le_div_iff₀ (pow_pos he _)]
  apply le_of_mul_le_mul_right _ (pow_pos he 4)
  rw [mul_assoc,← pow_add,show 8*j-4+4 = 8*j by omega,pow_mul,mul_comm,
    iteratedFDeriv_comp hf hG (order_le j)]
  unfold FormalMultilinearSeries.taylorComp
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ (ε^8)^j)).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ _ : OrderedFinpartition j, (A*K^j)*ε^4)
    (Finset.sum_le_sum fun c _ => ?_) ?_
  · refine (mul_le_mul_of_nonneg_left (c.norm_compAlongOrderedFinpartition_le
      (iteratedFDeriv ℝ c.length f (G x)) (fun i => iteratedFDeriv ℝ (c.partSize i) G x))
      (by positivity : 0 ≤ (ε^8)^j)).trans ?_
    have prod : (∏ i, (ε^8)^(c.partSize i)*‖iteratedFDeriv ℝ (c.partSize i) G x‖)
        ≤ (K*ε^4)^c.length := by
      simpa using (Finset.prod_le_prod (fun _ _ => by positivity)
        (fun i (_ : i ∈ Finset.univ) => gain he (c.partSize_pos i)
          (inner _ (c.partSize_pos i) ((c.partSize_le i).trans hN))))
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Chain.sizes_sum,mul_pow] at prod
    have hp := c.length_pos hj
    rw [mul_left_comm,mul_assoc A]
    exact mul_le_mul (outer _ hp (c.length_le.trans hN))
      (prod.trans (mul_le_mul (pow_le_pow_right₀ hK c.length_le)
        (pow_le_of_le_one (pow_pos he 4).le (pow_le_one₀ he.le hu) hp.ne')
        (by positivity) (by positivity))) (by positivity) hA
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun i => (Fintype.card (OrderedFinpartition i) : ℝ)*(A*K^i))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : j < N+1))) (by positivity)

/-- The physical datum is a germ of the pressure datum evaluated at the
inverse entrance label. No uniform first derivative of this inverse is assumed. -/
theorem entrance_field {c : ℝ} {p : Strip.Point 2}
    {Φ : Strip.Point 2 → ℝ} {G : Strip.Point 2 → Strip.Point 2} {u f : Strip.Point 2 → F}
    (he : 0 < ε) (hu : ε ≤ 1) (hc : 0 < c) (hA : 0 ≤ A)
    (hΦ : ContDiffAt ℝ ∞ Φ (G p)) (hG : ContDiffAt ℝ ∞ G p)
    (hf : ContDiffAt ℝ ∞ f (G p)) (germ : u =ᶠ[𝓝 p] f ∘ G)
    (floor : c*ε^4 ≤ fderiv ℝ Φ (G p) (Pi.single 0 1))
    (fixed : ∀ᶠ y in 𝓝 p, ∀ j : Fin 2, G y j.succ = y j.succ)
    (level : ∀ᶠ y in 𝓝 p, Φ (G y) = y 0)
    (pos : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j Φ (G p)‖ ≤ A)
    (value : ∀ j : ℕ, 1 ≤ j → j ≤ N → ‖iteratedFDeriv ℝ j f (G p)‖ ≤ A) :
    ContDiffAt ℝ ∞ u p ∧ ∀ j : ℕ, 1 ≤ j → j ≤ N →
      ‖iteratedFDeriv ℝ j u p‖ ≤ fieldPrice A (price A (1+c⁻¹*(A+‖axis‖+1)) N) N /
        ε^(8*j-4) := by
  have inv := entrance_slice he hu hc hA hΦ hG floor fixed level pos
  exact field_comp he hu hA ((le_max_left _ _).trans (price_lower _ _ _))
    hf hG germ value (fun j hj hn => (inv j hj hn).1)

/-- Dilation and translation cost exactly the power of the scale.
Using a continuous linear equivalence avoids a global smoothness hypothesis. -/
theorem dilation (u : E → F) (center z : E) (hs : 0 < σ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => u (center + σ • y)) z‖ ≤
      σ^n*‖iteratedFDeriv ℝ n u (center + σ • z)‖ := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse
    (σ • ContinuousLinearMap.id ℝ E) (σ⁻¹ • ContinuousLinearMap.id ℝ E)
    (fun y => inv_smul_smul₀ hs.ne' y) (fun y => smul_inv_smul₀ hs.ne' y)
  have hL : ‖(e : E →L[ℝ] E)‖ ≤ σ := by
    refine (e : E →L[ℝ] E).opNorm_le_bound hs.le ?_
    intro y
    change ‖σ • y‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]
  have h := e.iteratedFDerivWithin_comp_right (fun y => u (center+y))
    uniqueDiffOn_univ (x := z) (Set.mem_univ _) n
  simp only [Set.preimage_univ,iteratedFDerivWithin_univ,iteratedFDeriv_comp_add_left] at h
  change ‖iteratedFDeriv ℝ n ((fun y => u (center+y)) ∘ e) z‖ ≤ _
  rw [h,mul_comm]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa using pow_le_pow_left₀ (norm_nonneg _) hL n

def normalized (ε σ : ℝ) (center : E) (base : F) (u : E → F) (z : E) : F :=
  ε⁻¹ • (u (center + σ • z) - base)

theorem scaled_positive (he : 0 < ε) (hs : 0 < σ) (hσ : σ ≤ ε^8)
    (center z : E) (u : E → F) (hn : 1 ≤ n)
    (bound : ‖iteratedFDeriv ℝ n u (center + σ • z)‖ ≤ K/ε^(8*n-4)) :
    ‖iteratedFDeriv ℝ n (fun y => u (center + σ • y)) z‖ ≤ K*ε^4 :=
  (dilation u center z hs n).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hσ n) (norm_nonneg _)).trans
      (gain he hn bound))

theorem normalized_at (he : 0 < ε) (hu : ε ≤ 1) (hs : 0 < σ) (hσ : σ ≤ ε^8)
    (hK : 0 ≤ K) {z : E} (smooth : ContDiffAt ℝ ∞ u (center + σ • z))
    (near : ‖u (center + σ • z) - base‖ ≤ B*ε)
    (bound : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ‖iteratedFDeriv ℝ n u (center + σ • z)‖ ≤ K/ε^(8*n-4)) :
    ContDiffAt ℝ ∞ (normalized ε σ center base u) z ∧ ∀ n : ℕ, n ≤ N →
      ‖iteratedFDeriv ℝ n (normalized ε σ center base u) z‖ ≤ max B K := by
  let w := fun y => u (center + σ • y)
  have hw : ContDiffAt ℝ ∞ w z := smooth.comp z
    (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id))
  have diff := hw.sub (contDiffAt_const (c := base))
  refine ⟨contDiffAt_const.smul diff,?_⟩
  intro n hn
  unfold normalized
  rw [iteratedFDeriv_const_smul_apply' (diff.of_le (order_le n))]
  refine (norm_smul_le ε⁻¹ (iteratedFDeriv ℝ n (fun y => w y - base) z)).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_comm ε]
  by_cases h : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero]
    exact near.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
  have ht : 1 ≤ n := by omega
  have ider : iteratedFDeriv ℝ n (fun y => w y - base) z = iteratedFDeriv ℝ n w z := by
    simp only [sub_eq_add_neg]
    rw [iteratedFDeriv_add_apply' (hw.of_le (order_le n)) contDiffAt_const,
      iteratedFDeriv_const_of_ne h,Pi.zero_apply,add_zero]
  rw [ider]
  exact (scaled_positive he hs hσ center z u ht (bound n ht hn)).trans
    (mul_le_mul (le_max_right _ _) (pow_le_of_le_one he.le hu (by decide : (4:ℕ) ≠ 0))
      (by positivity) (hK.trans (le_max_right _ _)))

theorem normalized_ball (he : 0 < ε) (hu : ε ≤ 1) (hs : 0 < σ) (hσ : σ ≤ ε^8)
    (hK : 0 ≤ K) (data : ∀ z : E, ‖z‖ ≤ 2 →
      let p := center + σ • z
      ContDiffAt ℝ ∞ u p ∧ ‖u p - base‖ ≤ B*ε ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ N → ‖iteratedFDeriv ℝ n u p‖ ≤ K/ε^(8*n-4)) :
    ∀ z : E, ‖z‖ ≤ 2 → ContDiffAt ℝ ∞ (normalized ε σ center base u) z ∧
      ∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n (normalized ε σ center base u) z‖ ≤ max B K := by
  intro z hz
  obtain ⟨sm,cl,b⟩ := data z hz
  exact normalized_at he hu hs hσ hK sm cl b

def augPrice (B : ℝ) : ℝ :=
  ‖Aug.lift (E := State) (W := ℝ)‖ * B + ‖Aug.extra (E := State) (W := ℝ)‖

theorem augPrice_nonneg (hB : 0 ≤ B) : 0 ≤ augPrice B := by unfold augPrice; positivity

/-- Also pay for the passive amplitude used in the local MHD solve. -/
theorem augment {g : E → State} (he : 0 < ε) (hu : ε ≤ 1)
    (smooth : ContDiffAt ℝ ∞ g x)
    (bound : ∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n g x‖ ≤ B) :
    ContDiffAt ℝ ∞ (fun y => Aug.pair (g y) ε) x ∧
    (∀ n : ℕ, n ≤ N → ‖iteratedFDeriv ℝ n (fun y => Aug.pair (g y) ε) x‖ ≤ augPrice B) ∧
    ‖Aug.physical (Aug.pair (g x) ε)‖ ≤ B := by
  let L := Aug.lift (E := State) (W := ℝ)
  let R := Aug.extra (E := State) (W := ℝ)
  have eq : (fun y => Aug.pair (g y) ε) = fun y => (L ∘ g) y + R ε :=
    funext fun _ => Aug.pair_add _ _
  have hL := L.contDiff.contDiffAt.comp x smooth
  rw [eq]
  refine ⟨hL.add contDiffAt_const,?_,?_⟩
  · intro n hn
    rw [iteratedFDeriv_add_apply' (hL.of_le (order_le n)) contDiffAt_const,
      L.iteratedFDeriv_comp_left smooth (order_le n)]
    refine (norm_add_le _ _).trans (add_le_add
      ((L.norm_compContinuousMultilinearMap_le _).trans
        (mul_le_mul_of_nonneg_left (bound n hn) (norm_nonneg L))) ?_)
    by_cases h : n = 0
    · subst n
      rw [norm_iteratedFDeriv_zero]
      exact (R.le_opNorm ε).trans (mul_le_of_le_one_right (norm_nonneg R)
        (by rwa [Real.norm_eq_abs,abs_of_pos he]))
    · rw [iteratedFDeriv_const_of_ne h,Pi.zero_apply,norm_zero]
      exact norm_nonneg _
  · simpa only [Aug.physical_pair,norm_iteratedFDeriv_zero] using bound 0 (Nat.zero_le _)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.entrance_field
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.normalized_ball
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CollarInverse.augment
