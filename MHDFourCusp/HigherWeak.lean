import MHDFourCusp.TerminalBand
import MHDFourCusp.TopWeak

/-!
# All pure time derivatives on a fixed terminal band

At each order the label interval used by the maximum principle can be
chosen after the coefficient bound. The two vertical edges avoid the
singular label. Compactness then gives a bound on every fixed smaller
band. The amplitude has been fixed once and for all.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations PlaneRays Set Filter Topology
open WeakEstimate (RawStrip)
open scoped ContDiff

variable {i : Family} {U : Field} {K : Set State} {l t b r a d B C : ℝ} {n : ℕ}

/-- Each noncentral label may have a different bound at each order. -/
def Edges (i : Family) (U : Field) (l t b r : ℝ) :=
  ∀ a ∈ interval b r, a ≠ b → ∀ m : ℕ, ∃ M : ℝ, ∀ s ∈ Ico l t, ∀ j, j ≠ i →
    |waveJet i U j m (s,a)| ≤ M

def Prior (i : Family) (U : Field) (l t : ℝ) (n : ℕ) (A : Set ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ Ico l t ×ˢ A, RawStrip i U (X U i) q n 1 B 1

theorem Prior.mono {A A' : Set ℝ} (h : Prior i U l t n A) (hs : A' ⊆ A) :
    Prior i U l t n A' := by
  obtain ⟨B,hB,hb⟩ := h
  exact ⟨B,hB,fun q hq => hb q ⟨hq.1,hs hq.2⟩⟩

theorem Prior.union {A A' : Set ℝ} (h : Prior i U l t n A) (h' : Prior i U l t n A') :
    Prior i U l t n (A ∪ A') := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨C,_,hc⟩ := h'
  refine ⟨max B C,le_max_of_le_left hB,?_⟩
  intro q hq
  have aux (D : ℝ) (hd : D ≤ max B C) (raw : RawStrip i U (X U i) q n 1 D 1) :
      RawStrip i U (X U i) q n 1 (max B C) 1 := by
    obtain ⟨h₁,h₂,h₃⟩ := raw_iff.mp raw
    exact raw_iff.mpr ⟨h₁.trans hd,h₂.trans hd,fun j hj m hm => (h₃ j hj m hm).trans hd⟩
  rcases hq.2 with hq'|hq'
  · exact aux _ (le_max_left _ _) (hb q ⟨hq.1,hq'⟩)
  · exact aux _ (le_max_right _ _) (hc q ⟨hq.1,hq'⟩)

namespace Band
variable (h : Band i U K l t b r)
include h

theorem bottom (m : ℕ) :
    ∃ M : ℝ, ∀ y ∈ interval b r, ∀ j, |waveJet i U j m (l,y)| ≤ M := by
  have has (j : Family) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ interval b r,
      |waveJet i U j m (l,y)| ≤ M := by
    have hc : ContinuousOn (fun y => waveJet i U j m (l,y)) (interval b r) := by
      intro y hy
      have hs := h.smooth_wave (q := (l,y)) ⟨left_mem_Ico.mpr h.start,hy⟩ j m
      exact (hs.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨max A 0,le_max_right _ _,fun y hy => by
      simpa only [Real.norm_eq_abs] using (hA y hy).trans (le_max_left A 0)⟩
  obtain ⟨M,_,hM⟩ := Mixed.finite_bound has
    (fun _ _ _ hle H y hy => (H y hy).trans hle)
  exact ⟨M,fun y hy j => hM j y hy⟩

theorem boundary (e : Edges i U l t b r) (hd : 0 < d)
    (sub : interval a d ⊆ interval b r) (h₁ : a-d ≠ b) (h₂ : a+d ≠ b) (m : ℕ) :
    ∃ M : ℝ, ∀ q ∈ region l t a d, LabelBarrier.edge l a d q →
      ∀ j, j ≠ i → |waveJet i U j m q| ≤ M := by
  have hab : a-d ≤ a+d := by linarith
  obtain ⟨A,ha⟩ := e _ (sub (left_mem_Icc.mpr hab)) h₁ m
  obtain ⟨B,hb⟩ := e _ (sub (right_mem_Icc.mpr hab)) h₂ m
  obtain ⟨C,hc⟩ := h.bottom m
  refine ⟨max C (max A B),?_⟩
  rintro ⟨s,y⟩ hq (he|he|he) j hj
  · change s = l at he
    subst s
    exact (hc y (sub hq.2) j).trans (le_max_left _ _)
  · change y = a-d at he
    subst y
    exact (ha _ hq.1 j hj).trans ((le_max_left _ _).trans (le_max_right _ _))
  · change y = a+d at he
    subst y
    exact (hb _ hq.1 j hj).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem next (e : Edges i U l t b r) (n : ℕ) (hB : 0 ≤ B) :
    ∃ ρ > (0:ℝ), ∀ a d, 0 < d → d ≤ ρ → interval a d ⊆ interval b r →
      a-d ≠ b → a+d ≠ b →
      (∀ q ∈ region l t a d, RawStrip i U (X U i) q n 1 B 1) →
      Prior i U l t (n+1) (interval a d) := by
  obtain ⟨δ,hδ,sign⟩ := h.gap_min
  obtain ⟨C,hC,source⟩ := TopWeak.transport_raw h.compact h.oblique hB n
  refine ⟨δ/(4*(C+1)),by positivity,?_⟩
  intro a d hd hsmall sub h₁ h₂ raw
  have sub' (q) (hq : q ∈ region l t a d) : q ∈ region l t b r := ⟨hq.1,sub hq.2⟩
  obtain ⟨A,hA⟩ := h.boundary e hd sub h₁ h₂ (n+1)
  let I := {j : Family // j ≠ i}
  have hn : Nonempty I := by
    by_cases he : i = .leftFast
    · exact ⟨⟨.rightFast,by rw [he]; decide⟩⟩
    · exact ⟨⟨.leftFast,Ne.symm he⟩⟩
  let G : I → Scalar := fun j => gap i j U (X U i)
  let F : I → Scalar := fun j => waveJet i U j (n+1)
  have hyp : LabelBarrier.Hypotheses (Interaction.spacing (X U i)) G F l t a d C δ A := by
    refine ⟨fun q hq j => (h.smooth_wave (sub' q hq) j _).differentiableAt (by simp),
      fun q hq => (h.positive _ (sub' q hq)).le,?_,?_,
      fun q hq he j => hA q hq he _ j.2⟩
    · intro j
      obtain ⟨σ,hσ,hg⟩ := sign j
      exact ⟨σ,hσ,fun q hq => hg _ (sub' _ hq)⟩
    · intro q hq Z hZ hz j
      have member := sub' q hq
      exact source i U (X U i) q 1 1 1 zero_le_one le_rfl le_rfl
        (h.live q member) (h.ray q member) (h.smooth q member).self_of_nhds
        (h.chart q member).here (h.state q member) (raw q hq) Z hZ
        (fun k hk => hz ⟨k,hk⟩) _ j.2
  have small : 4*C*d ≤ δ := by
    have := (le_div_iff₀ (by positivity : (0:ℝ)<4*(C+1))).mp hsmall
    linarith
  obtain ⟨M,_,hm⟩ := LabelBarrier.bounded hyp hd hδ small
  refine ⟨max B M,le_max_of_le_left hB,?_⟩
  intro q hq
  obtain ⟨hj,hv,hw⟩ := raw_iff.mp (raw q hq)
  refine raw_iff.mpr ⟨le_max_of_le_left hj,le_max_of_le_left hv,?_⟩
  intro j hji m hmn
  rcases Nat.lt_or_eq_of_le hmn with hl|rfl
  · exact le_max_of_le_left (hw j hji _ (Nat.le_of_lt_succ hl))
  · exact le_max_of_le_right (hm q hq ⟨j,hji⟩)

theorem neighborhood (e : Edges i U l t b r) (n : ℕ)
    (ha : a ∈ Ioo (b-r) (b+r)) :
    ∃ d : ℝ, 0 < d ∧ interval a d ⊆ interval b r ∧ Prior i U l t n (interval a d) := by
  induction n with
  | zero =>
    let d := min (a-(b-r)) (b+r-a)
    have hd : 0 < d := lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2)
    have hsub : interval a d ⊆ interval b r :=
      Icc_subset_Icc (by linarith only [show d ≤ a-(b-r) from min_le_left _ _])
        (by linarith only [show d ≤ b+r-a from min_le_right _ _])
    exact ⟨d,hd,hsub,Prior.mono h.base hsub⟩
  | succ n ih =>
    obtain ⟨d,hd,hsub,B,hB,hb⟩ := ih
    obtain ⟨ρ,hρ,hstep⟩ := h.next e n hB
    let w := if a = b then 1 else |a-b|/2
    have hw : 0 < w := by
      unfold w
      split
      · exact zero_lt_one
      · rename_i hne
        exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    let v := min w (min d ρ)
    have hv : 0 < v := lt_min hw (lt_min hd hρ)
    have hsmall : v ≤ w := min_le_left _ _
    have h₁ : v ≤ d := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : v ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
    have edges : a-v ≠ b ∧ a+v ≠ b := by
      by_cases he : a = b
      · constructor <;> linarith
      simp only [w,if_neg he] at hsmall
      constructor
      · intro heq
        rw [abs_of_pos (show 0 < a-b by linarith)] at hsmall
        linarith
      · intro heq
        rw [abs_of_neg (show a-b < 0 by linarith)] at hsmall
        linarith
    have sub : interval a v ⊆ interval a d :=
      Icc_subset_Icc (by linarith) (by linarith)
    refine ⟨v,hv,sub.trans hsub,hstep a v hv h₂ (sub.trans hsub) edges.1 edges.2 ?_⟩
    exact fun q hq => hb q ⟨hq.1,sub hq.2⟩

theorem higher (e : Edges i U l t b r) (n : ℕ) (hd : d < r) :
    Prior i U l t n (interval b d) := by
  refine (show IsCompact (interval b d) from isCompact_Icc).induction_on
    (p := Prior i U l t n) ?_ (fun _ _ hs hp => hp.mono hs) (fun _ _ h₁ h₂ => h₁.union h₂) ?_
  · exact ⟨0,le_rfl,fun _ hq => False.elim hq.2⟩
  · intro a ha
    have ha' : a ∈ Ioo (b-r) (b+r) := ⟨lt_of_lt_of_le (by linarith) ha.1,
      lt_of_le_of_lt ha.2 (by linarith)⟩
    obtain ⟨v,hv,_,hb⟩ := h.neighborhood e n ha'
    exact ⟨interval a v,mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (sub_lt_self _ hv) (lt_add_of_pos_right _ hv)),hb⟩

end Band
end MHDFourCusp.Terminal
end
