import MHDFourCusp.TiltedActualWordCurl
import MHDFourCusp.TiltedClockCurl
import MHDFourCusp.SmallChange

/-!
The first lemmas identify the component curls with those in the
packed weighted bound.
The last two lemmas work directly with the B correction in the current.
No bound on Ri is needed.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord

open Cusp Filter Topology
open PressureRows (Chart D Axis dy db clockChange)
open Divergence (dt)
open scoped ContDiff

/-- Project after the restored clock hit. The projection is constant. -/
theorem lowerClock_step_project {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →L[ℝ] F) (l : Point → ℝ) (α : Word) (i : Index)
    (f : Point → E) {x : Point}
    (hl : ContDiffAt ℝ ∞ l x) (hf : ContDiffAt ℝ ∞ f x) :
    P (lowerClock l α (step i f) x) =
      lowerClock l α (step i (P ∘ f)) x := by
  have hpf : ContDiffAt ℝ ∞ (P ∘ f) x :=
    (contDiffAt_const (c := P)).clm_apply hf
  have hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
    ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl
  have he : (fun z => l z • step i (P ∘ f) z) =ᶠ[𝓝 x]
      (fun z => P (l z • step i f z)) := by
    filter_upwards [hd] with z hz
    have hs : step i (P ∘ f) z = P (step i f z) :=
      (PressureRows.HasD.eval hz (Cartesian.e i) |>.linear P).value
    rw [hs, map_smul]
  have hjet : jet α (step i (P ∘ f)) x = P (jet α (step i f) x) := by
    rw [← jet_cons i α (P ∘ f), ← jet_cons i α f]
    exact jet_linear hf P (i :: α)
  have hprod : jet α (fun z => l z • step i (P ∘ f) z) x =
      P (jet α (fun z => l z • step i f z) x) :=
    (jet_congr he α).self_of_nhds.trans (jet_linear (hl.smul (step_smooth hf i)) P α)
  rw [clockScalar_word l _ α hl (step_smooth hpf i),
    clockScalar_word l _ α hl (step_smooth hf i), map_add, map_smul, hjet] at hprod
  exact (add_left_cancel hprod).symm

/-- The linear jet identity as a germ. Only eventual first differentiability
is used at each induction step. -/
theorem jet_linear_at_germ {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : Point} {f : Point → E} (hf : ContDiffAt ℝ ∞ f x)
    (P : E →L[ℝ] F) (α : Word) :
    jet α (fun z => P (f z)) =ᶠ[𝓝 x] fun z => P (jet α f z) := by
  induction α generalizing f with
  | nil => exact Filter.EventuallyEq.rfl
  | cons i α ih =>
    have hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
      ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ h => h.differentiableAt le_rfl
    have he : step i (fun z => P (f z)) =ᶠ[𝓝 x] fun z => P (step i f z) := by
      filter_upwards [hd] with z hz
      exact (PressureRows.HasD.eval hz (Cartesian.e i) |>.linear P).value
    rw [jet_cons i α (fun z => P (f z)), jet_cons i α f]
    exact (jet_congr he α).trans (ih (step_smooth hf i))

/-- The projection of the differentiated native packed word is the
physical derivative of its projected word. The inverse clock need only
tend to the chosen point for this identification. -/
theorem entrance_word_project_diff {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (P : Q →L[ℝ] E) (j : PressureEnergy.Dir)
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hi : Tendsto (fun z => clockChange t dt (fun u => (g u)⁻¹) (z-d₀))
      (𝓝 (affineClock t d₀ g x)) (𝓝 x))
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x)) :
    P (gradient (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x) (index j)) =
      D (PressureEnergy.vec j) (nativeAffineWord t d₀ g α (P ∘ state q)) (affineClock t d₀ g x) := by
  have he : (fun z => P (nativeAffineWord t d₀ g α (state q) z)) =ᶠ[𝓝 (affineClock t d₀ g x)]
      nativeAffineWord t d₀ g α (P ∘ state q) :=
    hi.eventually (jet_linear_at_germ hf P α).symm
  rw [vec_eq]
  exact (((PressureRows.HasD.eval hd (Cartesian.e (index j))).linear P).congr he).value.symm

namespace Recovery.Product

/-- All slots used for the three curls come from the column in the divergence. -/
theorem entrance_column_curl_slots (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word) (j : PressureEnergy.Dir)
    (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hi : Tendsto (fun z => clockChange t dt (fun u => (g u)⁻¹) (z-d₀))
      (𝓝 (affineClock t d₀ g x)) (𝓝 x))
    (hd : DifferentiableAt ℝ (nativeAffineWord t d₀ g α (state q)) (affineClock t d₀ g x)) :
    let p := affineClock t d₀ g x
    let u := PressureEnergy.Graph.diff (Top.entranceWordColumn q t d₀ g α) p j
    u.j = D (PressureEnergy.vec j) (nativeAffineWord t d₀ g α q.J) p ∧
    (∀ i, u.k i = D (PressureEnergy.vec j) (nativeAffineWord t d₀ g α (q.K i)) p) ∧
    ∀ i, u.w i = D (PressureEnergy.vec j) (nativeAffineWord t d₀ g α (q.W i)) p := by
  have hu : PressureEnergy.Graph.diff (Top.entranceWordColumn q t d₀ g α)
      (affineClock t d₀ g x) j =
      StripNorm.column (gradient (nativeAffineWord t d₀ g α (state q))
        (affineClock t d₀ g x) (index j)) := column_diff hd j
  dsimp only
  rw [hu]
  constructor
  · exact entrance_word_project_diff q t d₀ g x α
      ((ContinuousLinearMap.fst ℝ ℝ PressureRows.Slopes).comp (Frame.G (Fin 2) State))
      j hf hi hd
  constructor
  · intro i
    exact entrance_word_project_diff q t d₀ g x α
      ((ContinuousLinearMap.snd ℝ State ℝ).comp (sideValueMap i)) j hf hi hd
  · intro i
    exact entrance_word_project_diff q t d₀ g x α
      ((ContinuousLinearMap.fst ℝ State ℝ).comp (sideValueMap i)) j hf hi hd

set_option maxHeartbeats 1000000 in
/-- All three physical derivative differences at the same entrance point.
The clock multiplier estimates remain premises, as in pulled_clock_curl_joint. -/
theorem native_affine_word_curls_weighted (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (x : Point) (α : Word)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z ∧ D dt g z = 0 ∧
      D db g z = 0 ∧ g z ≠ 0)
    (hv : ∀ᶠ z in 𝓝 x, q.Valid (affineClock t d₀ g z))
    (hInv : ∀ᶠ z in 𝓝 x, g z ≠ 0 ∧ g (clockChange t dt g z) = g z)
    (hl : ∀ i, ContDiffAt ℝ ∞ (entranceClockSlope t g i) x)
    (hJ : ContDiffAt ℝ ∞ (q.J ∘ affineClock t d₀ g) x)
    (hK : ∀ i, ContDiffAt ℝ ∞ (q.K i ∘ affineClock t d₀ g) x)
    (hW : ∀ i, ContDiffAt ℝ ∞ (q.W i ∘ affineClock t d₀ g) x)
    (hdJ : DifferentiableAt ℝ (nativeAffineWord t d₀ g α q.J) (affineClock t d₀ g x))
    (hdK : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.K i)) (affineClock t d₀ g x))
    (hdW : ∀ i, DifferentiableAt ℝ (nativeAffineWord t d₀ g α (q.W i)) (affineClock t d₀ g x))
    (N : ℕ) (m ε Γ : ℝ)
    (hm : 0 < m) (he : 0 ≤ ε) (hΓ : 0 ≤ Γ)
    (hmJ : m ≤ q.J (affineClock t d₀ g x)) (hJ1 : q.J (affineClock t d₀ g x) ≤ 1)
    (hα : α.length ≤ N) (hf : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hclockG : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := ℝ × PressureRows.Slopes) (entranceClockSlope t g i)) x‖ ≤ Γ)
    (hclockW : ∀ (i : Fin 2) (β : Word), 0 < β.length → β.length ≤ N →
      ‖jet β (clockScalar (F := Fin 2 → State) (entranceClockSlope t g i)) x‖ ≤ Γ) :
    let F := affineClock t d₀ g
    let HJ := nativeAffineWord t d₀ g α q.J
    let HK := fun i => nativeAffineWord t d₀ g α (q.K i)
    let HW := fun i => nativeAffineWord t d₀ g α (q.W i)
    m ^ (power α + 3/10) *
      (ε * (∑ i : Fin 2, |D db (HK i) (F x) - D (dy i) HJ (F x)|) +
       ε * (∑ i : Fin 2, ∑ j : Fin 2, |D (dy i) (HK j) (F x) - D (dy j) (HK i) (F x)|) +
       Real.sqrt (q.J (F x)) *
         (∑ i : Fin 2, ∑ j : Fin 2, ‖D (dy i) (HW j) (F x) - D (dy j) (HW i) (F x)‖)) ≤
      18 * ((2:ℝ)^N * (Γ * pulledScaledSize q F ε N m x)) := by
  let F := affineClock t d₀ g
  let l := entranceClockSlope t g
  let G := Frame.G (Fin 2) State
  let W := (ContinuousLinearMap.snd ℝ State (Fin 2 → State)).comp (Frame.H (Fin 2) State)
  let LG (i : Fin 2) := lowerClock (l i) α (step none (G ∘ (state q ∘ F))) x
  let LW (i : Fin 2) := lowerClock (l i) α (step none (W ∘ (state q ∘ F))) x
  have hsG : ContDiffAt ℝ ∞ (G ∘ (state q ∘ F)) x :=
    (contDiffAt_const (c := G)).clm_apply hf
  have hsW : ContDiffAt ℝ ∞ (W ∘ (state q ∘ F)) x :=
    (contDiffAt_const (c := W)).clm_apply hf
  have pj (i : Fin 2) :
      lowerClock (l i) α (step none (q.J ∘ F)) x = (LG i).1 :=
    (lowerClock_step_project (ContinuousLinearMap.fst ℝ ℝ PressureRows.Slopes)
      (l i) α none _ (hl i) hsG).symm
  have pk (i j : Fin 2) :
      lowerClock (l i) α (step none (q.K j ∘ F)) x = (LG i).2 j :=
    (lowerClock_step_project
      ((ContinuousLinearMap.proj j : PressureRows.Slopes →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ PressureRows.Slopes))
      (l i) α none _ (hl i) hsG).symm
  have pw (i j : Fin 2) :
      lowerClock (l i) α (step none (q.W j ∘ F)) x = LW i j :=
    (lowerClock_step_project (ContinuousLinearMap.proj j : (Fin 2 → State) →L[ℝ] State)
      (l i) α none _ (hl i) hsW).symm
  obtain ⟨hn,hk,hw⟩ := native_affine_word_curls q t d₀ g x α ht hb hy hg hv hInv
    hl hJ hK hW hdJ hdK hdW
  dsimp only
  simp only [hn, hk, hw]
  simp only [F, l] at pj pk pw
  simp only [pj, pk, pw]
  exact pulled_clock_curl_joint q F x α N m ε Γ l hm (hmJ.trans hJ1) he hΓ
    (hm.le.trans hmJ) hJ1 hα hf hclockG hclockW

/-- Drop the singular test first, then replace M(Ri j) by C j R. -/
theorem tested_B_curl_no_Ri (q : Chart) (x : Point) (hv : q.Valid x)
    (u : TimeData) (i : Fin 2) (n : ℝ) (k : Fin 2 → ℝ) :
    let c := (symbols q.e).coeff (pack (q.data x))
    metric (q.U x) (Corrected.B c u i)
        (c.M (-(n • c.V) + ∑ j, k j • c.Ri j)) =
      metric (q.U x) (c.Y u i)
        (-(n • c.M c.V) + ∑ j, k j • c.C j c.R) := by
  let c := (symbols q.e).coeff (pack (q.data x))
  have hr : ∀ j, c.M (c.Ri j) = c.C j c.R := fun j => (hv.slope j).2
  refine (corrected_test_M_image q x hv u i
    (-(n • c.V) + ∑ j, k j • c.Ri j)).trans ?_
  change metric (q.U x) (c.Y u i) (c.M (-(n • c.V) + ∑ j, k j • c.Ri j)) =
    metric (q.U x) (c.Y u i) (-(n • c.M c.V) + ∑ j, k j • c.C j c.R)
  simp only [map_add, map_neg, map_sum, map_smul, hr]

/-- The remaining vector is estimated in the fixed pressure unit.
The normal term keeps one more power of the amplitude. -/
theorem B_curl_size_no_Ri (q : Chart) (x : Point) {ε P : ℝ}
    (h : SmallChange.Bounds q x ε P) (n : ℝ) (k : Fin 2 → ℝ) :
    let c := Top.c q x
    ‖-(n • c.M c.V) + ∑ j, k j • c.C j c.R‖ ≤
      P^2 * (ε^2 * |n| + ε * ∑ j, |k j|) := by
  let c := Top.c q x
  have hp : 0 ≤ P := le_trans zero_le_one h.one
  have hv : ‖c.M c.V‖ ≤ P * (P * ε^2) :=
    (c.M.le_opNorm c.V).trans (mul_le_mul h.M h.V (norm_nonneg _) hp)
  have hr (j : Fin 2) : ‖c.C j c.R‖ ≤ P * (P * ε) :=
    ((c.C j).le_opNorm c.R).trans (mul_le_mul (h.C j) h.R (norm_nonneg _) hp)
  have hk : ‖∑ j, k j • c.C j c.R‖ ≤ ∑ j, |k j| * (P * (P * ε)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)
  change ‖-(n • c.M c.V) + ∑ j, k j • c.C j c.R‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul, Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg n)) hk).trans_eq ?_
  rw [← Finset.sum_mul]
  ring

end Recovery.Product
end MHDFourCusp.MHD.PressureWord
