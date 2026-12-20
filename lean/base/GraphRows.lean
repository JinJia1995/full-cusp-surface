import Fine

/-!
# The first derivatives of coefficients in graph rows

Check the alternative in First directly for constants, J and J times a
smooth bounded coefficient. A fourth kind of entry has a bounded first
derivative and differentiates a field with a known unweighted spatial
bound. This is where the recovery of normal derivatives is needed.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

variable {T Ω ι τ E F : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C B : ℝ} {α : List ι}
  {ν : τ → ι} {A : τ → F → ℝ} {Z : τ → F →L[ℝ] ℝ} {f : F → ℝ}

/-- At time hits the factor is one. At spatial hits it is √J. -/
def factor (P : Family T Ω) (t i : ι) (s : T) (z : Ω) :=
  if i = t then (1 : ℝ) else Real.sqrt (P.J s z)

omit [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
theorem spacing_factor (P : Family T Ω) (t i : ι) (s : T) (z : Ω) :
    0 ≤ P.J s z ∧ P.J s z ≤ factor P t i s z := by
  have h := (P.pos s).le.trans (P.lo s z)
  refine ⟨h,?_⟩
  unfold factor
  split
  · exact P.hi s z
  · exact Singleton.spacing_le_root h (P.hi s z)

def Shifted (m : Measure Ω) (P : Family T Ω) (d : ℕ) (e : ι → E) (t l : ι)
    (X : T → Ω → E) (q r : T → E → F) (α : List ι) (U : F →L[ℝ] ℝ) : Prop :=
  ∀ i, i ∈ α →
    Control m (Selection.flat P)
      (Slice.weight P d (Exchange.shift i l α).length ((Exchange.shift i l α).count t))
      (fun s z => mixed e (Exchange.shift i l α) ((U ∘ q s) - (U ∘ r s)) (X s z))

def Recovered (m : Measure Ω) (P : Family T Ω) (d : ℕ) (e : ι → E) (t l : ι)
    (X : T → Ω → E) (q r : T → E → F) (α : List ι) (U : F →L[ℝ] ℝ) : Prop :=
  ∀ i, i ∈ α →
    Control m (Selection.flat P)
      (Selection.adjusted P d α.length (α.count t) (-3/10))
      (fun s z => mixed e (Exchange.shift i l α) ((U ∘ q s) - (U ∘ r s)) (X s z))

/-- The four possibilities concern only a single coefficient and the
state component it differentiates. No product estimate occurs here. -/
def Entry (m : Measure Ω) (P : Family T Ω) (d : ℕ) (e : ι → E) (t l : ι)
    (X : T → Ω → E) (q r : T → E → F) (α : List ι) (J a : F → ℝ)
    (U : F →L[ℝ] ℝ) (B : ℝ) : Prop :=
  (∃ c : ℝ, a = fun _ => c) ∨ a = J ∨
  (∃ b : F → ℝ, a = J * b ∧ ContDiff ℝ ∞ b ∧
    (∀ s z, ‖b (q s (X s z))‖ ≤ B) ∧
    ∀ i ∈ α, ∀ s z, ‖Commutator.directional e i (b ∘ q s) (X s z)‖ ≤ B) ∨
  (l ≠ t ∧ (∀ i ∈ α, ∀ s z, ‖Commutator.directional e i (a ∘ q s) (X s z)‖ ≤ B) ∧
    (Shifted m P d e t l X q r α U ∨ Recovered m P d e t l X q r α U))

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem Data.entries_first (h : Data m P d N e t X q r K C) (ν : τ → ι)
    {J : F → ℝ} (hj : ContDiff ℝ ∞ J) (je : ∀ s z, J (q s (X s z)) = P.J s z)
    (hB : 0 ≤ B) (jd : ∀ i ∈ α, ∀ s z,
      ‖Commutator.directional e i (J ∘ q s) (X s z)‖ ≤ B * factor P t i s z)
    (he : ∀ j, Entry m P d e t (ν j) X q r α J (A j) (Z j) B) :
    First m P d e t X q r ν α A Z (B * B + B) := by
  intro j i hi _
  have hb : B ≤ B*B+B := le_add_of_nonneg_left (mul_self_nonneg _)
  have hp (s : T) (z : Ω) : 0 ≤ factor P t i s z :=
    (spacing_factor P t i s z).1.trans (spacing_factor P t i s z).2
  rcases he j with ⟨c,hc⟩ | hj' | ⟨b,ha,hb',hsize,hdb⟩ | ⟨_,ha,hsh⟩
  · left
    intro s z
    rw [hc]
    change ‖fderiv ℝ (fun _ : E => c) (X s z) (e i)‖ ≤ (B*B+B) * factor P t i s z
    rw [fderiv_const_apply, ContinuousLinearMap.zero_apply, norm_zero]
    exact mul_nonneg (hB.trans hb) (hp s z)
  · left
    intro s z
    rw [hj']
    exact (jd i hi s z).trans (mul_le_mul_of_nonneg_right hb (hp s z))
  · left
    intro s z
    have eq : A j ∘ q s = (J ∘ q s) * (b ∘ q s) := by rw [ha]; rfl
    rw [eq, (Commutator.smooth_rules e).map_mul i (hj.comp (h.state s)) (hb'.comp (h.state s)),
      Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
    obtain ⟨h0,h1⟩ := spacing_factor P t i s z
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, show (J ∘ q s) (X s z) = P.J s z from je s z, Real.norm_of_nonneg h0]
    refine (add_le_add
      (mul_le_mul (jd i hi s z) (hsize s z) (norm_nonneg _) (mul_nonneg hB (hp s z)))
      (mul_le_mul h1 (hdb i hi s z) (norm_nonneg _) (hp s z))).trans ?_
    change B * factor P t i s z * B + factor P t i s z * B ≤
      (B * B + B) * factor P t i s z
    exact le_of_eq (by ring)
  · exact Or.inr ⟨fun s z => (ha i hi s z).trans hb, hsh.imp (fun hu => hu i hi) (fun hu => hu i hi)⟩

variable [Fintype τ]

/-- A constant time matrix produces no time correction. -/
theorem timeTerm_constant (e : ι → E) (t : ι) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (q r : E → F)
    (hc : ∀ j, ν j = t → ∃ c, A j = fun _ => c) (x : E) :
    timeTerm e t ν α A Z q r x = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases ht : ν j = t
  · obtain ⟨c,he⟩ := hc j ht
    simp [ht,he,Commutator.directional,Function.comp_def]
  · exact if_neg ht

/-- The coefficient of the unique nonconstant time entry is J. -/
theorem timeTerm_spacing (e : ι → E) (t : ι) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (q r : E → F)
    (j₀ : τ) (ht : ν j₀ = t) (J : F → ℝ) (hj : A j₀ = J)
    (hc : ∀ j, j ≠ j₀ → ν j = t → ∃ c, A j = fun _ => c) (x : E) :
    timeTerm e t ν α A Z q r x =
      (α.count t : ℝ) * Commutator.directional e t (J ∘ q) x *
        mixed e α ((Z j₀ ∘ q) - (Z j₀ ∘ r)) x := by
  unfold timeTerm
  rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _), if_pos ht, hj]
  intro j _ hne
  by_cases hd : ν j = t
  · obtain ⟨c,he⟩ := hc j hne hd
    simp [hd,he,Commutator.directional,Function.comp_def]
  · exact if_neg hd


/- Geometry variables need no separate estimate at a shifted index. The
complementary estimate and the fact that their projection kills H suffice. -/
omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem Data.shift_geometry (h : Data m P d N e t X q r K C) (l : ι) (U : F →L[ℝ] ℝ)
    (πH : F →L[ℝ] F) (hu : ∀ v, U (πH v) = 0)
    (hn : α.length = N) (hg : ∀ β : List ι, β.length = N → Geometry m P d e t X q r β πH) :
    Shifted m P d e t l X q r α U := by
  intro i hi
  let β := Exchange.shift i l α
  have hb : β.length = N := by
    have hp := List.length_pos_of_mem hi
    rw [show β = l :: α.erase i from rfl, List.length_cons, List.length_erase_of_mem hi]
    omega
  have hh := hg β hb
  unfold Geometry at hh
  refine hh.scale (norm_nonneg U) ?_
  intro s z
  have eq : (U ∘ q s) - (U ∘ r s) = U ∘ (q s - r s) := by
    funext x
    simp
  rw [eq,mixed_projection e _ (q := q s - r s) ((h.state s).sub (h.ref s)) U]
  have hu' := U.le_opNorm (mixed e β (q s - r s) (X s z) -
    πH (mixed e β (q s - r s) (X s z)))
  rwa [map_sub,hu,sub_zero] at hu'

variable [Fintype ι]

/-- The estimate for a row with J times the time derivative of one
component. Other entries in the time matrix may be constant. -/
theorem Data.spacing_row (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (πH : F →L[ℝ] F) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (ba : ∀ j s x, ‖mixed e α (A j ∘ r s) (X s x)‖ ≤ B)
    (dz : ∀ j s x, ‖directional e (ν j) (Z j ∘ q s) (X s x)‖ ≤ B)
    (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ)) (hg : Geometry m P d e t X q r α πH)
    (j₀ : τ) (ht : ν j₀ = t) (J : F → ℝ) (ha : A j₀ = J)
    (hc : ∀ j, j ≠ j₀ → ν j = t → ∃ c, A j = fun _ => c)
    (je : ∀ s z, J (q s (X s z)) = P.J s z)
    (jd : ∀ i ∈ α, ∀ s z, ‖Commutator.directional e i (J ∘ q s) (X s z)‖ ≤ B * factor P t i s z)
    (he : ∀ j, Entry m P d e t (ν j) X q r α J (A j) (Z j) B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, Slice.weight P d N (α.count t) s *
      Exchange.size m 1 (fun x => source e ν α A Z f (q s) (r s) (X s x) +
        (α.count t : ℝ) * Commutator.directional e t (J ∘ q s) (X s x) *
          mixed e α ((Z j₀ ∘ q s) - (Z j₀ ∘ r s)) (X s x) -
        limited e ν α A Z f πH (q s) (r s) (X s x)) ≤
          L * P.μ s ^ (-3/10 : ℝ) * P.F s := by
  have hb : B ≤ B*B+B := le_add_of_nonneg_left (mul_self_nonneg _)
  have hs := h.entries_first ν (ha ▸ hA j₀ : ContDiff ℝ ∞ J) je hB jd he
  have hw := h.fine ν hA Z hf πH (hB.trans hb)
    (fun j β hβ s x => (bg j β hβ s x).trans hb)
    (fun j s x => (ba j s x).trans hb) (fun j s x => (dz j s x).trans hb) hn htop hs hg
  simpa only [Function.comp_def,corrected,timeTerm_spacing e t ν α A Z _ _ j₀ ht J ha hc] using hw

end
end Cusp.Composition
