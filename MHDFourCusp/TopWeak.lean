import MHDFourCusp.RawBootstrap

/-!
# Transport of the next weak time derivative

Fix a single point of a principal chart. Let Z bound the weak time
derivatives of order N+1 there. The Leibniz formula cannot put N+1
derivatives on two factors, so one factor of 1+Z suffices even for
the quadratic source. We divide the transported field and its source
by this same number, held constant in a neighborhood of the point.
The commuted equation then recovers the lower label derivatives with
the original constants. No estimate on an interval or lower bound
for the spacing is used.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.TopWeak
open Set Filter Topology MHD Commuted
open MHD.PlaneEquations (gap weakSource linear quadratic)
open scoped ContDiff

variable {N : ℕ} {q : Point} {f g : Field} {A B C H Z : ℝ}

/-- A single extra factor A is allowed at the last order. -/
structure TopJet (N : ℕ) (q : Point) (f : Field) (H A : ℝ) : Prop where
  low : Jet N q f H
  high : Jet (N+1) q f (H*A)

namespace TopJet

theorem of_jet (hf : Jet (N+1) q f H) (ha : 1 ≤ A) : TopJet N q f H A :=
  ⟨⟨hf.smooth,fun k hk => hf.bound k (Nat.le_succ_of_le hk)⟩,
    hf.mono (le_mul_of_one_le_right hf.nonneg ha)⟩

theorem add (hf : TopJet N q f B A) (hg : TopJet N q g C A) :
    TopJet N q (fun y => f y + g y) (B+C) A :=
  ⟨hf.low.add hg.low,(hf.high.add hg.high).mono (by rw [add_mul])⟩

theorem sum {ι : Type*} [Fintype ι] {w : ι → Field}
    (h : ∀ j, TopJet N q (w j) B A) :
    TopJet N q (fun y => ∑ j, w j y) (Fintype.card ι * B) A :=
  ⟨Jet.sum (fun j => (h j).low),
    (Jet.sum (fun j => (h j).high)).mono (by rw [mul_assoc])⟩

/-- In each summand at least one derivative order is at most N. -/
theorem mul (hf : TopJet N q f B A) (hg : TopJet N q g C A) :
    TopJet N q (fun y => f y * g y) (2^(N+1) * (B*C)) A := by
  have hb := hf.low.nonneg
  have hc := hg.low.nonneg
  refine ⟨(hf.low.mul hg.low).mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) (mul_nonneg hb hc)),
    ⟨hf.low.smooth.mul hg.low.smooth,?_⟩⟩
  intro m hm
  have hh : 0 ≤ B*C*A := by
    rw [mul_assoc]
    exact mul_nonneg hb hg.high.nonneg
  rw [leibniz m hf.low.smooth hg.low.smooth]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ) * (B*C*A) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkm := Finset.mem_range.mp hk
      rw [abs_mul,abs_mul,Nat.abs_cast]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_or_gt k N with lo | hi
      · rw [mul_assoc B C]
        exact mul_le_mul (hf.low.bound k lo) (hg.high.bound _ (by omega)) (abs_nonneg _) hb
      · rw [mul_right_comm B C A]
        exact mul_le_mul (hf.high.bound k (by omega)) (hg.low.bound _ (by omega))
          (abs_nonneg _) hf.high.nonneg
    _ = 2^m * (B*C*A) := by
      have h : ∑ k ∈ Finset.range (m+1), (m.choose k : ℝ) = 2^m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [← Finset.sum_mul,h]
    _ ≤ _ := by
      rw [mul_assoc (2^(N+1) : ℝ)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) hh

theorem forcing {v J : Field} {a : Family → Field} {b : Family → Family → Field}
    {w : Family → Field}
    (hv : TopJet N q v H A) (hJ : TopJet N q J H A)
    (ha : ∀ k, TopJet N q (a k) H A) (hb : ∀ k l, TopJet N q (b k l) H A)
    (hw : ∀ k, TopJet N q (w k) H A) :
    TopJet N q (Commuted.forcing v J a b w) (forcingCost (N+1) (Fintype.card Family) H) A :=
  (hv.mul (sum (fun k => (ha k).mul (hw k)))).add
    (hJ.mul (sum (fun k => sum (fun l => ((hb k l).mul (hw k)).mul (hw l)))))

end TopJet

private theorem D_scale (v : Point) (c : ℝ) (hf : Smooth f q) :
    D v (fun y => c * f y) =ᶠ[𝓝 q] fun y => c * D v f y := by
  filter_upwards [(hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by decide)).eventually
    (by decide)] with y hy
  exact DFunLike.congr_fun ((hy.differentiableAt le_rfl).hasFDerivAt.const_mul c).fderiv v

private theorem T_scale (n : ℕ) (c : ℝ) (hf : Smooth f q) :
    T n (fun y => c * f y) q = c * T n f q := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [T_succ',T_congr n (D_scale _ c hf),ih (D_smooth _ hf),T_succ']

private theorem source_scale (n : ℕ) (J g c : ℝ) (hf : Smooth f q) :
    Crossing.source (T n (fun y => c * f y)) q J g =
      c * Crossing.source (T n f) q J g := by
  have hs : Smooth (fun y => c * f y) q := contDiffAt_const.mul hf
  have hl : L (T n (fun y => c * f y)) q = c * L (T n f) q := by
    rw [← T_L _ hs,← T_L _ hf]
    unfold L
    rw [T_congr n (D_scale _ c hf),T_scale _ _ (D_smooth _ hf)]
  change J * D (1,0) (T n (fun y => c * f y)) q + g * L (T n (fun y => c * f y)) q =
    c * (J * D (1,0) (T n f) q + g * L (T n f) q)
  rw [hl,← T_succ,← T_succ,T_scale _ _ hf]
  ring

private theorem normalize_jet (ha : 0 < A) (hf : Jet N q f (H*A)) :
    Jet N q (fun y => A⁻¹ * f y) H := by
  refine ⟨contDiffAt_const.mul hf.smooth,fun n hn => ?_⟩
  rw [T_scale _ _ hf.smooth,abs_mul,abs_of_pos (inv_pos.mpr ha),inv_mul_eq_div]
  exact (div_le_iff₀ ha).mpr (hf.bound _ hn)

variable {J g₀ W F : Field} {R δ : ℝ}

private theorem scale_eq (c : ℝ) (he : EquationAt J g₀ W F q) :
    EquationAt J g₀ (fun y => c * W y) (fun y => c * F y) q := by
  refine ⟨he.smoothJ,he.smoothGap,contDiffAt_const.mul he.smoothW,?_⟩
  filter_upwards [he.equation,D_scale (1,0) c he.smoothW,D_scale (0,1) c he.smoothW]
    with z hz ht hl
  unfold L at *
  rw [ht,hl,← hz]
  ring

/-- The normalizing number is a constant at this stage. In particular
it need not be differentiable as a function of the chart point. -/
theorem transport_scaled (ha : 0 < A) (he : EquationAt J g₀ W F q)
    (hJ : Jet N q J H) (hg : Jet N q g₀ H) (hgap : δ ≤ |g₀ q|)
    (hw : Jet N q W (H*A)) (hf : Jet N q F (R*A))
    (sc : Scale H R δ 1 1) :
    |Crossing.source (T N W) q (J q) (g₀ q)| ≤ transportCost H R δ N * A := by
  have hb : Bounds N H R δ 1 1 J g₀ (fun y => A⁻¹ * W y) (fun y => A⁻¹ * F y) q := by
    refine ⟨scale_eq _ he,hJ.bound 0 (Nat.zero_le _),?_,hgap,?_,?_,?_⟩
    · exact fun n _ hn => by simpa only [mul_one] using hJ.bound n hn
    · exact fun n _ hn => by simpa only [mul_one] using hg.bound n hn
    · exact fun n hn => by simpa only [mul_one] using (normalize_jet ha hw).bound n hn
    · exact fun n hn => by simpa only [mul_one] using (normalize_jet ha hf).bound n hn
  have h := hb.transport sc le_rfl
  rw [source_scale _ _ _ _ he.smoothW,abs_mul,abs_of_pos (inv_pos.mpr ha),
    inv_mul_eq_div,mul_one,mul_one] at h
  exact (div_le_iff₀ ha).mp h

variable {K : Set State}

/-- Different characteristic families have a common positive separation
on a compact subset of the oblique states. -/
theorem speed_gap (hc : IsCompact K) (ho : K ⊆ oblique) :
    ∃ δ > (0:ℝ), ∀ i j : Family, j ≠ i → ∀ u ∈ K,
      δ ≤ |eigenvalue j u - eigenvalue i u| := by
  have hp (ij : Family × Family) : ∃ δ > (0:ℝ), ij.2 ≠ ij.1 → ∀ u ∈ K,
      δ ≤ |eigenvalue ij.2 u - eigenvalue ij.1 u| := by
    by_cases h : ij.2 = ij.1
    · exact ⟨1,zero_lt_one,fun hn => (hn h).elim⟩
    have hf : ContinuousOn (fun u => |eigenvalue ij.2 u - eigenvalue ij.1 u|) K :=
      fun u hu => ((eigenvalue_smooth ij.2 (ho hu)).continuousAt.sub
        (eigenvalue_smooth ij.1 (ho hu)).continuousAt).abs.continuousWithinAt
    obtain ⟨δ,hd,hh⟩ := hc.exists_forall_le' hf (a := (0:ℝ)) (fun u hu =>
      abs_pos.mpr (sub_ne_zero.mpr ((eigenvalue_injective (ho hu)).ne h)))
    exact ⟨δ,hd,fun _ => hh⟩
  choose c hc' hb using hp
  obtain ⟨ij,_,hij⟩ := Finset.univ.exists_min_image c
    (show (Finset.univ : Finset (Family × Family)).Nonempty from
      ⟨(Family.leftFast,Family.leftFast),Finset.mem_univ _⟩)
  exact ⟨c ij,hc' ij,fun i j h u hu =>
    (hij (i,j) (Finset.mem_univ _)).trans (hb (i,j) h u hu)⟩

private theorem zero_time (k : ℕ) : T k (fun _ => (0:ℝ)) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [T_succ,ih]; funext; simp [D]

variable {d : PureTime.Input K N B}

/-- Only the foreign components enter the hypothesis. -/
theorem waves (hB : 0 ≤ B) (hH : B ≤ H) (h₁ : 1 ≤ H) (hz : 0 ≤ Z)
    (hw : ∀ k, k ≠ d.i → |T (N+1) (d.W k) d.q| ≤ Z) (k : Family) :
    TopJet N d.q (d.W k) H (1+Z) := by
  have hlow : Jet N d.q (d.W k) H := (d.waves hB le_rfl k).mono
    ((mul_le_of_le_one_right hB d.eta_le).trans hH)
  refine ⟨hlow,⟨hlow.smooth,?_⟩⟩
  intro m hm
  rcases lt_or_eq_of_le hm with hlt | rfl
  · exact (hlow.bound m (by omega)).trans
      (le_mul_of_one_le_right hlow.nonneg (le_add_of_nonneg_right hz))
  apply le_trans _ ((le_add_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num) : Z ≤ 1+Z).trans
    (le_mul_of_one_le_left (by positivity) h₁))
  by_cases hk : k = d.i
  · subst k
    rw [PureTime.Input.W,PlaneEquations.weak_self,zero_time,abs_zero]
    exact hz
  exact hw k hk

/-- The polynomial source, including all the variable coefficients,
uses only one copy of the top-order factor. -/
theorem source_jet (hB : 0 ≤ B) (hH : B ≤ H) (h₁ : 1 ≤ H)
    (h : PureTime.Pure d H) (hz : 0 ≤ Z)
    (hw : ∀ k, k ≠ d.i → |T (N+1) (d.W k) d.q| ≤ Z) (j : Family) :
    TopJet N d.q (weakSource d.i j d.U d.X) (forcingCost (N+1) (Fintype.card Family) H)
      (1+Z) := by
  have ha : 1 ≤ 1+Z := le_add_of_nonneg_right hz
  have hv : Jet (N+1) d.q d.v H :=
    h.strong.v.mono (mul_le_of_le_one_right (hB.trans hH) d.upper)
  exact TopJet.forcing (TopJet.of_jet hv ha) (TopJet.of_jet h.strong.J ha)
    (fun k => TopJet.of_jet (h.coeff (.linear d.i j k)).jet ha)
    (fun k l => TopJet.of_jet (h.coeff (.quadratic j k l)).jet ha)
    (waves hB hH h₁ hz hw)

/-- The pointwise estimate is uniform over all the scales allowed in
PureTime.Input, including ε = η = 1. Its constant depends only on K,
the order N and the lower-order bound B. -/
theorem transport (hc : IsCompact K) (ho : K ⊆ oblique) (hB : 0 ≤ B) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (d : PureTime.Input K N B) (Z : ℝ), 0 ≤ Z →
      (∀ k, k ≠ d.i → |T (N+1) (d.W k) d.q| ≤ Z) →
      ∀ j, j ≠ d.i →
        |Crossing.source (T (N+1) (d.W j)) d.q (d.J d.q) (gap d.i j d.U d.X d.q)| ≤
          C*(1+Z) := by
  obtain ⟨δ,hd,hgap⟩ := speed_gap hc ho
  obtain ⟨H₀,h₀,pure⟩ := PureTime.uniform hc ho hB N
  let H := max 1 H₀
  have h₁ : 1 ≤ H := le_max_left _ _
  have hH : B ≤ H := h₀.trans (le_max_right _ _)
  have hh : 0 ≤ H := hB.trans hH
  let R := forcingCost (N+1) (Fintype.card Family) H
  have sc : Scale H R δ 1 1 :=
    ⟨hh,forcingCost_nonneg _ _ hh,hd,zero_le_one,le_rfl,le_rfl⟩
  refine ⟨transportCost H R δ (N+1),sc.transport_nonneg _,?_⟩
  intro d Z hz hw j hj
  have h : PureTime.Pure d H :=
    ⟨(pure d).strong.mono (le_max_right _ _),fun t => ((pure d).coeff t).mono (le_max_right _ _)⟩
  exact transport_scaled (by positivity : 0 < 1+Z)
    (d.ray.transport d.sol hj d.smoothU d.smoothX) h.strong.J
    (h.coeff (.gap d.i j)).jet (hgap d.i j hj _ d.state)
    (waves hB hH h₁ hz hw j).high (source_jet hB hH h₁ h hz hw j).high sc

/-- The same estimate in the raw strip convention, with the physical
transport numerator written out. -/
theorem transport_raw (hc : IsCompact K) (ho : K ⊆ oblique) (hB : 0 ≤ B) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (i : Family) (U : PlaneEquations.Field) (X : Field) (q : Point)
      (b ε : ℝ) (p : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ p →
      PlaneEquations.SolutionAt b U (Interaction.graph X q) →
      PlaneEquations.CharacteristicAt i U X q →
      ContDiffAt ℝ ∞ U (Interaction.graph X q) → ContDiffAt ℝ ∞ X q →
      U (Interaction.graph X q) ∈ K → WeakEstimate.RawStrip i U X q N p B ε →
      ∀ Z : ℝ, 0 ≤ Z →
      (∀ k, k ≠ i → |T (N+1) (PlaneEquations.weak i U X k) q| ≤ Z) →
      ∀ j, j ≠ i →
        let F := T (N+1) (PlaneEquations.weak i U X j)
        |Interaction.spacing X q * fderiv ℝ F q (1,0) +
          gap i j U X q * fderiv ℝ F q (0,1)| ≤ C*(1+Z) := by
  obtain ⟨C,hC,estimate⟩ := transport hc ho hB N
  refine ⟨C,hC,?_⟩
  intro i U X q b ε p he hs hp sol ray hu hx hk raw
  exact estimate (raw.input he hs hp sol ray hu hx hk)

end MHDFourCusp.TopWeak
end
