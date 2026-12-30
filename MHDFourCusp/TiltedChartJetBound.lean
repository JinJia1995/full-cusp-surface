import MHDFourCusp.TiltedChartTrial

/-!
# Unscaled pressure derivatives on all open trial slices

The quantitative trace estimate controls the raw packed words at the
entrance and at the chosen time. The available time interval is short
enough to charge one unit for each error. Expanding one Cartesian slot
at a time costs a factor of four per derivative, with no loss at zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart)
open MaterialShrink (normalUnits normalUnits_lower)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem axes_norm (l : Point →L[ℝ] E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j : Index, ‖l (Cartesian.e j)‖ ≤ B) : ‖l‖ ≤ 4*B := by
  refine l.opNorm_le_bound (by positivity) ?_
  intro z
  have basis : (∑ j : Index, z j • Cartesian.e j) = z := by
    funext j
    simp [Cartesian.e,Finset.sum_apply,Pi.single_apply,eq_comm]
  calc
    ‖l z‖ = ‖∑ j : Index, z j • l (Cartesian.e j)‖ := by
      conv_lhs => rw [← basis,map_sum]
      simp_rw [map_smul]
    _ ≤ ∑ _ : Index, ‖z‖ * B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm z j) (h j) (norm_nonneg _) (norm_nonneg _)
    _ = 4*B*‖z‖ := by
      have card : Fintype.card Index = 4 := by simp [Index,Cartesian.Index]
      rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
      push_cast
      ring

/-- Bound the multilinear operator norm using only words of the same
order. In particular the empty word controls the zeroth derivative. -/
theorem iterated_norm_of_cartesian_words {f : Point → E} {x : Point} {B : ℝ}
    (hB : 0 ≤ B) (hf : ContDiffAt ℝ ∞ f x) (n : ℕ)
    (h : ∀ β : Word, β.length = n → ‖jet β f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ 4^n*B := by
  induction n generalizing f with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact h [] rfl
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
    intro v
    rw [show (4:ℝ)^(n+1)*B*(∏ j, ‖v j‖) = 4*(4^n*B*(∏ j, ‖v j‖)) by ring]
    apply axes_norm _ (by positivity)
    intro j
    have bound := ih (step_smooth hf j) (fun β hb => by
      rw [← jet_cons]
      exact h _ (by rw [List.length_cons,hb]))
    let e := ContinuousLinearMap.apply ℝ E (Cartesian.e j)
    change ‖iteratedFDeriv ℝ n (e ∘ fderiv ℝ f) x‖ ≤ 4^n*B at bound
    rw [e.iteratedFDeriv_comp_left (i := n) (hf.fderiv_right (m := ∞) (by simp))
      (WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞))))] at bound
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right bound (by positivity))

theorem Budget.packed_bound (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
    ∀ s ∈ Ico 0 d.T, ∀ y : Icc a b, ∀ β : Word, β.length ≤ 12 →
      ‖jet β (state d.q ∘ d.F) (atLabel s y)‖ ≤ w.B₀+2 := by
  have small : ∀ᶠ ε : ℝ in 𝓝 0, (w.B₀+1)*((51/49)*ε^50) < 1 :=
    (show ContinuousAt (fun x : ℝ => (w.B₀+1)*((51/49)*x^50)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,small.filter_mono nhdsWithin_le_nhds,
    packed_last (X := State) w.A w.C (Cartesian.spatial 2) Cartesian.e none some
      (fun _ => Option.some_ne_none _) (fun j => Cartesian.spatial_single j)
      w.E w.Δ w.area w.B₀ w.J₀ w.hΔ w.ha w.hB i] with ε he fee pack
  intro P u q₀ t₀ a b g d
  have width : w.Δ*ε^2 ≤ b 0-a 0 := by
    linarith only [d.left,d.right,mul_pos w.hΔ (pow_pos he.1 2)]
  obtain ⟨_,⟨_,last⟩,trace⟩ := pack a b d.sub d.sides width d.area 0 d.T d.N
    (state d.q ∘ d.F) (fun β => jet β (d.q.Φ ∘ d.F)) d.S d.pos d.order d.low
    (fun s hs y => ⟨(d.data s hs y).1.valid.positive,(d.data s hs y).2.2.2.1⟩)
    (fun y => ⟨d.cap y,d.rate y⟩) d.jets d.paid d.upper
    (fun short => d.restart (by simpa only [zero_add] using short))
  intro s hs y β hβ
  obtain ⟨v,_,_,dev,entry⟩ := trace β hβ
  let L := fun t => jet β (state d.q ∘ d.F) (atLabel t y)
  have init : ‖L 0‖ ≤ w.B₀ := by
    refine (normalUnits_lower he.1 he.2.le _).trans ?_
    have eq := jet_linear (d.data 0 ⟨le_rfl,d.pos⟩ y).2.2.2.1.self_of_nhds (normalUnits ε) β
    exact (congrArg norm eq.symm).trans_le (d.jets y β (by omega))
  have top : ‖v y‖ - ‖L 0‖ ≤ ε^5 := (norm_sub_norm_le _ _).trans (entry y)
  have now : ‖L s‖ - ‖v y‖ ≤ (w.B₀+1)*(d.T-s) := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [norm_sub_rev]
    exact dev s hs y
  have time : d.T-s ≤ (51/49)*ε^50 := (sub_le_sub_left hs.1 _).trans last.duration
  have cost := mul_le_mul_of_nonneg_left time (add_nonneg w.hB zero_le_one)
  have one : ε^5 ≤ 1 := pow_le_one₀ he.1.le he.2.le
  change ‖L s‖ ≤ _
  linarith only [init,top,now,cost,fee,one]

private def spacing : Q →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) State)

theorem Trial.spacing_smooth {P : Problem 2 State} {u : Development P} {q₀ : Chart}
    {t₀ ε : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} {i : Family} {w : Budget}
    (d : Trial u q₀ t₀ i ε g w) (s : ℝ) (hs : s ∈ Ico 0 d.T) (y : Icc a b) :
    ContDiffAt ℝ ∞ (d.q.J ∘ d.F) (atLabel s y) :=
  spacing.contDiff.contDiffAt.comp _ (d.data s hs y).2.2.2.1.self_of_nhds

theorem Budget.jet_bound_order (w : Budget) (i : Family) (N : ℕ) (hN : N ≤ 12) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
    ∀ s ∈ Ico 0 d.T, ∀ y : Icc a b, ∀ β : Word, β.length ≤ N →
      ‖jet β (d.q.J ∘ d.F) (atLabel s y)‖ ≤ w.B₀+2 := by
  filter_upwards [w.packed_bound i] with ε packed
  intro P u q₀ t₀ a b g d s hs y β hβ
  let X := jet β (state d.q ∘ d.F) (atLabel s y)
  have eq : jet β (d.q.J ∘ d.F) (atLabel s y) = X.2.1.1 :=
    jet_linear (d.data s hs y).2.2.2.1.self_of_nhds spacing β
  rw [eq]
  exact (norm_fst_le X.2.1).trans ((norm_fst_le X.2).trans
    ((norm_snd_le X).trans (packed d s hs y β (by omega))))

theorem Budget.jet_bound (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
    ∀ s ∈ Ico 0 d.T, ∀ y : Icc a b, ∀ β : Word, β.length ≤ 4 →
      ‖jet β (d.q.J ∘ d.F) (atLabel s y)‖ ≤ w.B₀+2 :=
  w.jet_bound_order i 4 (by decide)

theorem Budget.iterated_bound_order (w : Budget) (i : Family) (N : ℕ) (hN : N ≤ 12) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
    ∀ s ∈ Ico 0 d.T, ∀ y : Icc a b, ∀ n : ℕ, n ≤ N →
      ‖iteratedFDeriv ℝ n (d.q.J ∘ d.F) (atLabel s y)‖ ≤ 4^N*(w.B₀+2) := by
  filter_upwards [w.jet_bound_order i N hN] with ε words
  intro P u q₀ t₀ a b g d s hs y n hn
  have hb : 0 ≤ w.B₀+2 := add_nonneg w.hB (by norm_num)
  refine (iterated_norm_of_cartesian_words hb (d.spacing_smooth s hs y) n
    (fun β eq => words d s hs y β (eq.trans_le hn))).trans ?_
  apply mul_le_mul_of_nonneg_right _ hb
  exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn

theorem Budget.iterated_bound (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {t₀ : ℝ} {a b : Strip.Point 2} {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w),
    ∀ s ∈ Ico 0 d.T, ∀ y : Icc a b, ∀ n : ℕ, n ≤ 4 →
      ‖iteratedFDeriv ℝ n (d.q.J ∘ d.F) (atLabel s y)‖ ≤ 256*(w.B₀+2) :=
  by simpa only [show (4:ℝ)^4 = 256 by norm_num] using w.iterated_bound_order i 4 (by decide)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.jet_bound
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.iterated_bound
