import MHDFourCusp.PhysicalWaves

/-!
# From spatial wave estimates to ordinary spacetime derivatives

A physical time derivative can be written as a characteristic derivative
minus a multiple of a spatial derivative. The wall calculus therefore
expresses all derivatives as sums of products of spatial wave derivatives.
No smallness of the latter is needed for a regular restart.

We bound the operator norm of the full iterated Fréchet derivative, so
the estimate applies to arbitrary time and space directions.
-/

set_option autoImplicit false
namespace MHDFourCusp
open Set Filter Topology
open scoped ContDiff
noncomputable section

namespace Wall
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι] {S : System E ι} {K : Set E} {n k d : ℕ} {f : Expr E}

/-- A wave derivative may be large if the spacing is close to zero. -/
theorem Jet.bounded (hf : Jet S n d f) (hc : IsCompact K) (ho : K ⊆ S.Ω)
    {B : ℝ} (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U z, Regular S U z → U z ∈ K →
      (∀ i l, l < n → |spatial S i l U z| ≤ B) → |f U z| ≤ C := by
  induction hf with
  | coefficient a ha =>
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f := a)
      (fun u hu => (ha _ (ho hu)).continuousAt.continuousWithinAt)
    refine ⟨|C|,abs_nonneg _,fun U z _ hz _ => ?_⟩
    exact (Real.norm_eq_abs _ ▸ hC _ hz : |a (U z)| ≤ C).trans (le_abs_self _)
  | wave j hj => exact ⟨B,hb,fun _ _ _ _ h => h j _ hj⟩
  | zero => exact ⟨0,le_rfl,fun _ _ _ _ _ => by simp⟩
  | @add n d f g _ _ ih jh =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨D,hd,hD⟩ := jh
    exact ⟨A+D,add_nonneg ha hd,fun U z hu hz h =>
      (abs_add_le (f U z) (g U z)).trans (add_le_add (hA U z hu hz h) (hD U z hu hz h))⟩
  | @mul n d d' f g _ _ ih jh =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨D,hd,hD⟩ := jh
    refine ⟨A*D,mul_nonneg ha hd,fun U z hu hz h => ?_⟩
    change |f U z * g U z| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hA U z hu hz h) (hD U z hu hz h) (abs_nonneg _) ha
  | weaken _ hn _ ih =>
    obtain ⟨A,ha,hA⟩ := ih
    exact ⟨A,ha,fun U z hu hz h => hA U z hu hz fun i l hl => h i l (hl.trans_le hn)⟩
  | congr _ he ih =>
    obtain ⟨A,ha,hA⟩ := ih
    exact ⟨A,ha,fun U z hu hz h => (congrArg abs (he U z hu)).symm.trans_le (hA U z hu hz h)⟩

def dt (f : Expr E) : Expr E := diff (fun _ => (1,0)) f

theorem Jet.dt (hf : Jet S n d f) (i : ι) : Jet S (n+1) d (dt f) := by
  have h : Jet S (n+1) 0 (coeff (S.c i)) := .coefficient _ (S.speed i)
  refine ((hf.D i).sub ((h.mul hf.dx).weaken le_rfl (by simp))).congr ?_
  intro U z _
  change Wall.D S i f U z - S.c i (U z) * Wall.dx f U z = fderiv ℝ (f U) z (1,0)
  rw [D_eq,add_sub_cancel_right]

private theorem axes (l : Point →L[ℝ] ℝ) {A B : ℝ}
    (ht : ‖l (1,0)‖ ≤ A) (hx : ‖l (0,1)‖ ≤ B) : ‖l‖ ≤ A+B := by
  have ha := (norm_nonneg _).trans ht
  have hb := (norm_nonneg _).trans hx
  refine l.opNorm_le_bound (add_nonneg ha hb) ?_
  intro v
  have he : v = v.1 • ((1,0):Point) + v.2 • ((0,1):Point) := by ext <;> simp
  calc
    ‖l v‖ = ‖v.1 • l (1,0) + v.2 • l (0,1)‖ := by
      rw [← map_smul,← map_smul,← map_add,← he]
    _ ≤ ‖v.1 • l (1,0)‖ + ‖v.2 • l (0,1)‖ := norm_add_le _ _
    _ ≤ (A+B)*‖v‖ := by
      rw [norm_smul,norm_smul,add_mul,mul_comm A,mul_comm B]
      exact add_le_add (mul_le_mul (norm_fst_le v) ht (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le v) hx (norm_nonneg _) (norm_nonneg _))

private theorem full_norm {f : Point → ℝ} {z : Point} (h : ContDiffAt ℝ ∞ f z)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ht : ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ f y (1,0)) z‖ ≤ A)
    (hx : ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ f y (0,1)) z‖ ≤ B) :
    ‖iteratedFDeriv ℝ (k+1) f z‖ ≤ A+B := by
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (add_nonneg ha hb) ?_
  intro v
  have eval (u : Point) (C : ℝ)
      (hc : ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ f y u) z‖ ≤ C) :
      ‖(iteratedFDeriv ℝ k (fderiv ℝ f) z v) u‖ ≤ C * ∏ i, ‖v i‖ := by
    let e := ContinuousLinearMap.apply ℝ ℝ u
    change ‖iteratedFDeriv ℝ k (e ∘ fderiv ℝ f) z‖ ≤ C at hc
    rw [e.iteratedFDeriv_comp_left (i := k) (h.fderiv_right (m := ∞) (by simp)) (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))] at hc
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [add_mul]
  exact axes _ (eval _ _ ht) (eval _ _ hx)

theorem Jet.full (hf : Jet S n d f) (i : ι) (hc : IsCompact K) (ho : K ⊆ S.Ω)
    {B : ℝ} (hb : 0 ≤ B) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U z, Regular S U z → U z ∈ K →
      (∀ j l, l < n+k → |spatial S j l U z| ≤ B) →
      ‖iteratedFDeriv ℝ k (f U) z‖ ≤ C := by
  induction k generalizing n f with
  | zero =>
    obtain ⟨C,hC,H⟩ := hf.bounded hc ho hb
    refine ⟨C,hC,fun U z hu hz h => ?_⟩
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact H U z hu hz h
  | succ k ih =>
    obtain ⟨A,ha,hA⟩ := ih (hf.dt i)
    obtain ⟨D,hd,hD⟩ := ih hf.dx
    refine ⟨A+D,add_nonneg ha hd,fun U z hu hz h => ?_⟩
    rw [show n + (k + 1) = n + 1 + k by omega] at h
    exact full_norm (hf.smooth hu) ha hd (hA U z hu hz h) (hD U z hu hz h)

end Wall

namespace Physical
open MHD Wall
open PlaneRays (Background X α)
open PlaneFlow (Below)

theorem vector_bound {x : State} {C : ℝ} (hc : 0 ≤ C) (h : ∀ l, ‖x l‖ ≤ C) :
    ‖x‖ ≤ Real.sqrt (Fintype.card Slot) * C := by
  rw [EuclideanSpace.norm_eq]
  have hs : (∑ l, ‖x l‖^2) ≤ (∑ _ : Slot, C^2) :=
    Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (h l) 2
  have hh := Real.sqrt_le_sqrt hs
  rwa [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.sqrt_mul (by positivity),
    Real.sqrt_sq hc] at hh

variable {K : Set State} {B m : ℝ}

/-- The k-th derivative of U needs spatial wave derivatives of order
strictly less than k. -/
theorem state_norm (k : ℕ) (hc : IsCompact K) (ho : K ⊆ oblique) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U z, Regular mhd U z → U z ∈ K →
      (∀ j l, l < k → |spatial mhd j l U z| ≤ B) → ‖iteratedFDeriv ℝ k U z‖ ≤ C := by
  let P (l : Slot) (C : ℝ) := ∀ U z, Regular mhd U z → U z ∈ K →
    (∀ j r, r < k → |spatial mhd j r U z| ≤ B) →
    ‖iteratedFDeriv ℝ k (coord l ∘ U) z‖ ≤ C
  have has (l : Slot) : ∃ C : ℝ, 0 ≤ C ∧ P l C := by
    have hf : Jet mhd 0 0 (coeff (coord l)) := .coefficient _ fun u _ => coord_smooth l u
    obtain ⟨C,hC,hf'⟩ := hf.full Family.leftFast hc ho hb k
    rw [zero_add] at hf'
    exact ⟨C,hC,hf'⟩
  obtain ⟨C,hC,h⟩ := Mixed.finite_bound has
    (fun _ _ _ he h₀ U z hu hz hj => (h₀ U z hu hz hj).trans he)
  refine ⟨Real.sqrt (Fintype.card Slot) * C,by positivity,?_⟩
  intro U z hu hz hj
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  rw [mul_assoc]
  refine vector_bound (by positivity) ?_
  intro l
  have hl := h l U z hu hz hj
  rw [(coord l).iteratedFDeriv_comp_left (i := k) hu.smooth
    (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))] at hl
  exact (ContinuousMultilinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right hl (by positivity))

theorem state_derivatives (N : ℕ) (hc : IsCompact K) (ho : K ⊆ oblique) (hb : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U z, Regular mhd U z → U z ∈ K →
      (∀ j l, l ≤ N → |spatial mhd j l U z| ≤ B) →
      ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k U z‖ ≤ C := by
  let P (n : Fin (N+2)) (C : ℝ) := ∀ U z, Regular mhd U z → U z ∈ K →
    (∀ j l, l < n.val → |spatial mhd j l U z| ≤ B) →
    ‖iteratedFDeriv ℝ n.val U z‖ ≤ C
  have has (n) : ∃ C, 0 ≤ C ∧ P n C := state_norm n.val hc ho hb
  obtain ⟨C,hC,h⟩ := Mixed.finite_bound has
    (fun _ _ _ he h₀ U z hu hz hj => (h₀ U z hu hz hj).trans he)
  refine ⟨C,hC,fun U z hu hz hj k hk => h ⟨k,by omega⟩ U z hu hz ?_⟩
  exact fun j l hl => hj j l (by dsimp at hl; omega)

/-- This local estimate has a single constant for all regular subgraphs.
Before the entry time the spacing condition is unnecessary. -/
theorem at_point (N : ℕ) (hc : IsCompact K) (ho : K ⊆ oblique)
    (hb : 0 ≤ B) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ → ℝ) U b z (p : ℕ) (A ε : ℝ),
      Background T U b K → Below T z → 0 ≤ ε → ε ≤ 1 →
      (Entry.All U N z (B*ε) ∨
        (Mixed.Uniform U N p A ε B z ∧
          ∀ i, |α U i z| ≤ A → m ≤ Bootstrap.J (X U) (α U) i z)) →
      ∀ k ≤ N+1, ‖iteratedFDeriv ℝ k U z‖ ≤ C := by
  obtain ⟨C,hC,hw⟩ := physical_waves N hb hm
  obtain ⟨D,hD,hd⟩ := state_derivatives N hc ho (add_nonneg hb hC)
  refine ⟨D,hD,?_⟩
  intro T U b z p A ε bg hz he hs h
  refine hd U z (Entry.regular bg hz) (bg.states z hz) ?_
  intro j l hl
  rcases h with h|⟨h,hm'⟩
  · exact (h j l hl).trans ((mul_le_of_le_one_right hb hs).trans (le_add_of_nonneg_right hC))
  · exact (hw T U b K z p A ε bg hz he hs h hm' j l hl).trans (le_add_of_nonneg_left hb)

end Physical
end
end MHDFourCusp
