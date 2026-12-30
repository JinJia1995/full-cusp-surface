import MHDFourCusp.TiltedMovingPath

/-!
# Calculus at the angular scale ε

A derivative of order j is priced at D^j. The structure of the
terminal equations lets us pay for each angular derivative by one
inverse power of ε, independently of the size of the next, auxiliary
physical derivative used to justify convergence of the traces.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X)
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Angles → E} {g : Angles → F} {z : Angles} {n : ℕ}
    {ε C D H M A a b τ : ℝ} {T q : Angles → ℝ}

/-- A pointwise bound on derivatives of strictly positive order. -/
def Jets (n : ℕ) (D : ℝ) (z : Angles) (f : Angles → E) : Prop :=
  ContDiffAt ℝ n f z ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f z‖ ≤ D^j

theorem Jets.pair (hf : Jets n D z f) (hg : Jets n D z g) :
    Jets n D z (fun v => (f v,g v)) := by
  refine ⟨hf.1.prodMk hg.1,?_⟩
  intro j hj hi
  have hi' : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
  have sm := hf.1.prodMk hg.1
  have fst := (ContinuousLinearMap.fst ℝ E F).iteratedFDeriv_comp_left sm hi'
  have snd := (ContinuousLinearMap.snd ℝ E F).iteratedFDeriv_comp_left sm hi'
  have p := hf.2 j hj hi
  have r := hg.2 j hj hi
  refine ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans p) ?_
  intro v
  rw [Prod.norm_def]
  apply max_le
  · have eq := DFunLike.congr_fun fst v
    change iteratedFDeriv ℝ j f z v = _ at eq
    exact (congrArg norm eq.symm).trans_le
      (((iteratedFDeriv ℝ j f z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right p (by positivity)))
  · have eq := DFunLike.congr_fun snd v
    change iteratedFDeriv ℝ j g z v = _ at eq
    exact (congrArg norm eq.symm).trans_le
      (((iteratedFDeriv ℝ j g z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right r (by positivity)))

theorem Jets.evaluate {u : E} {f : Angles → E →L[ℝ] F} (hf : Jets n D z f)
    (hu : ‖u‖ ≤ 1) : Jets n D z (fun v => f v u) := by
  refine ⟨hf.1.clm_apply contDiffAt_const,?_⟩
  intro j hj hi
  have h : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hi
  exact (norm_iteratedFDeriv_clm_apply_const hf.1 h).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (hf.2 j hj hi))

theorem Jets.constant (hD : 0 ≤ D) (v : E) : Jets n D z (fun _ => v) := by
  refine ⟨contDiffAt_const,?_⟩
  intro j hj _
  rw [iteratedFDeriv_const_of_ne (by omega : j ≠ 0),Pi.zero_apply,norm_zero]
  positivity

theorem Jets.identity : Jets n 1 z (fun v => v) := by
  refine ⟨contDiffAt_id,?_⟩
  intro j hj _
  cases j with
  | zero => omega
  | succ j =>
    have same : fderiv ℝ (fun v : Angles => v) = fun _ => ContinuousLinearMap.id ℝ Angles :=
      funext (fun x => (hasFDerivAt_id x).fderiv)
    rw [← norm_iteratedFDeriv_fderiv,same,one_pow]
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ j => simp [iteratedFDeriv_succ_const]

theorem Jets.graph (time : Jets n 1 z T) (label : Jets n 1 z q) :
    Jets n 1 z (trajectory T q) :=
  time.pair (Jets.identity.pair label)

theorem Jets.compose {G : E → F} (hf : Jets n D z f)
    (hg : ContDiffAt ℝ n G (f z))
    (outer : ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j G (f z)‖ ≤ H) :
    ‖iteratedFDeriv ℝ n (G ∘ f) z‖ ≤ (n.factorial : ℝ)*H*D^n := by
  let U := _root_.interior {x | ContDiffAt ℝ n G x}
  let V := _root_.interior {x | ContDiffAt ℝ n f x}
  have ou : IsOpen U := isOpen_interior
  have ov : IsOpen V := isOpen_interior
  have hu : f z ∈ U := mem_interior_iff_mem_nhds.mpr (hg.eventually (by simp))
  have hv : z ∈ V := mem_interior_iff_mem_nhds.mpr (hf.1.eventually (by simp))
  have gout : ContDiffOn ℝ n G U :=
    fun _ hx => (show ContDiffAt ℝ n G _ from interior_subset hx).contDiffWithinAt
  have fin : ContDiffOn ℝ n f V :=
    fun _ hx => (show ContDiffAt ℝ n f _ from interior_subset hx).contDiffWithinAt
  let W := V ∩ f ⁻¹' U
  have op : IsOpen W := fin.continuousOn.isOpen_inter_preimage ov ou
  have hw : z ∈ W := ⟨hv,hu⟩
  have bound := norm_iteratedFDerivWithin_comp_le (C := H) (D := D)
    gout (fin.mono (show W ⊆ V from inter_subset_left))
    (le_refl (n : WithTop ℕ∞)) ou.uniqueDiffOn op.uniqueDiffOn
    (show MapsTo f W U from fun _ hx => hx.2) hw
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i ou hu]; exact outer i hi)
    (fun i pos hi => by rw [iteratedFDerivWithin_of_isOpen i op hw]; exact hf.2 i pos hi)
  rwa [iteratedFDerivWithin_of_isOpen _ op hw] at bound

def factor (M : ℝ) : ℝ := ((9:ℕ).factorial : ℝ)*M + 1

theorem one_le_factor (hM : 0 ≤ M) : 1 ≤ factor M :=
  le_add_of_nonneg_left (by positivity)

theorem priced (he : ε ∈ Ioo 0 1) (hC : 0 ≤ C) (fee : |A| *C*ε ≤ M)
    (j : ℕ) (hj : 1 ≤ j) (h : j ≤ 9) :
    |A| *((j.factorial : ℝ)*C*1^j) ≤ (factor M / ε)^j := by
  have hM := (show 0 ≤ |A| *C*ε by have := he.1; positivity).trans fee
  have one : 1 ≤ factor M/ε := (one_le_div he.1).mpr (he.2.le.trans (one_le_factor hM))
  apply le_trans _ (le_self_pow₀ one (by omega : j ≠ 0))
  apply (le_div_iff₀ he.1).mpr
  rw [one_pow,mul_one,show |A| *((j.factorial : ℝ)*C)*ε =
      (j.factorial : ℝ)*(|A| *C*ε) by ring]
  have fac : (j.factorial : ℝ) ≤ (9:ℕ).factorial := by exact_mod_cast Nat.factorial_le h
  exact (mul_le_mul fac fee (by have := he.1; positivity) (by positivity)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem scaled [CompleteSpace E] {f : X → E} {B : ℝ}
    (hn : n ≤ 9) (he : ε ∈ Ioo 0 1) (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (time : ContDiff ℝ n T) (label : ContDiff ℝ n q)
    (inside : ∀ y, q y ∈ Ioo a b) (path : Jets n 1 z (trajectory T q))
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (pay : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ n+1 → ‖iteratedFDeriv ℝ j f v‖ ≤ B)
    (fine : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j f v‖ ≤ C)
    (hC : 0 ≤ C) (fee : |A| *C*ε ≤ M) :
    Jets n (factor M/ε) z (fun v => A • follow T q f v) := by
  have reg := follow_smooth hτ lo time label inside sm pay
  refine ⟨reg.contDiffAt.const_smul A,?_⟩
  intro j hj h
  have s : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast h
  rw [iteratedFDeriv_const_smul_apply' ((reg.of_le s).contDiffAt)]
  refine (norm_smul_le A (iteratedFDeriv ℝ j (follow T q f) z)).trans ?_
  rw [Real.norm_eq_abs]
  have price := follow_price hτ lo (time.of_le s) (label.of_le s) inside sm
    (fun v hv i hi => pay v hv i (hi.trans (Nat.succ_le_succ h)))
    (fun v hv i hi => fine v hv i (hi.trans h)) hC zero_le_one
    (z := z) (fun i pos hi => path.2 i pos (hi.trans h))
  exact (mul_le_mul_of_nonneg_left price (abs_nonneg _)).trans (priced he hC fee j hj (h.trans hn))

theorem unit_scaled [CompleteSpace E] {f : X → E} {B : ℝ}
    (hn : n ≤ 9) (he : ε ∈ Ioo 0 1) (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (time : ContDiff ℝ n T) (label : ContDiff ℝ n q)
    (inside : ∀ y, q y ∈ Ioo a b) (path : Jets n 1 z (trajectory T q))
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (pay : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ n+1 → ‖iteratedFDeriv ℝ j f v‖ ≤ B)
    (hB : 0 ≤ B) (fee : B ≤ M) :
    Jets n (factor M/ε) z (follow T q f) := by
  have price : |(1:ℝ)| *B*ε ≤ M := by
    rw [abs_one,one_mul]
    exact (mul_le_of_le_one_right hB he.2.le).trans fee
  simpa only [one_smul] using scaled hn he hτ lo time label inside path sm pay
    (fun v hv j hj => pay v hv j (Nat.le_succ_of_le hj)) hB price

theorem absorption (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j : ℕ, j ≤ 9 →
      ε^29*((j.factorial : ℝ)*H*(factor M/ε)^j) ≤ ε^16 := by
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), ε^4*((9:ℕ).factorial : ℝ)*H*factor M^9 < 1 :=
    (show ContinuousAt (fun x : ℝ => x^4*((9:ℕ).factorial : ℝ)*H*factor M^9) 0
      by fun_prop).eventually_lt continuousAt_const (by simp)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds] with ε he hs
  intro j hj
  have fac : (j.factorial : ℝ) ≤ (9:ℕ).factorial := by exact_mod_cast Nat.factorial_le hj
  have pos := he.1
  have one : 1 ≤ factor M/ε := (one_le_div he.1).mpr (he.2.le.trans (one_le_factor hM))
  calc
    _ ≤ ε^29*(((9:ℕ).factorial : ℝ)*H*(factor M/ε)^9) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right fac hH)
          (pow_le_pow_right₀ one hj) (pow_nonneg (zero_le_one.trans one) _) (by positivity))
        (by positivity)
    _ = ε^16*(ε^4*((9:ℕ).factorial : ℝ)*H*factor M^9) := by
      rw [div_pow]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hs.le

theorem derivative_price {G : E → Angles →L[ℝ] ℝ} {g : Angles → ℝ}
    (hf : Jets n (factor M/ε) z f) (he : 0 < ε)
    (reg : ContDiffAt ℝ n G (f z))
    (outer : ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j G (f z)‖ ≤ H)
    (eq : fderiv ℝ g = fun v => ε^29 • G (f v))
    (fee : ε^29*((n.factorial : ℝ)*H*(factor M/ε)^n) ≤ ε^16) :
    ‖iteratedFDeriv ℝ (n+1) g z‖ ≤ ε^16 := by
  have smooth : ContDiffAt ℝ n (G ∘ f) z := reg.comp z hf.1
  rw [← norm_iteratedFDeriv_fderiv,eq]
  change ‖iteratedFDeriv ℝ n (fun v => ε^29 • (G ∘ f) v) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' smooth]
  refine (norm_smul_le (ε^29) (iteratedFDeriv ℝ n (G ∘ f) z)).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (pow_pos he _)]
  exact (mul_le_mul_of_nonneg_left (hf.compose reg outer) (pow_pos he _).le).trans fee

#print axioms Jets.pair
#print axioms Jets.compose
#print axioms scaled
#print axioms absorption
#print axioms derivative_price
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
