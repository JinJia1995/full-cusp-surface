import RawMeasure
import RawSquare

/-!
# Squaring the estimates for all five equations

The normal, compatibility and slope equations occupy one output vector.
The transverse evolution uses a second vector in the same basis. Its
slope slot is ignored because the first vector already accounts for it.
We sum the squared coordinate constants before selecting a derivative
word or a slice.
-/

namespace Cusp.StripNorm.Frozen
open MeasureTheory Slice Weights
noncomputable section

variable {T Ω κ : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [DecidableEq κ]

def RawScalar (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (t : κ)
    (f : T → List κ → Ω → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List κ, α.length ≤ N → ∀ s,
    Continuous (f s α) ∧ Exchange.weight (P.μ s) (s₀ d) t α * Exchange.size m 1 (f s α) ≤
      L * (P.μ s) ^ (-(4 : ℝ)/5) * P.F s

def RawMoment (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (t : κ)
    (f : T → List κ → Ω → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ α : List κ, α.length ≤ N → ∀ s,
    Integrable (f s α) m ∧
    Exchange.weight (P.μ s) (s₀ d) t α ^ 2 * (∫ z, f s α z ∂m) ≤
      C * (P.μ s) ^ (-(8 : ℝ)/5) * (P.F s) ^ 2

variable {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {t : κ}

theorem RawMoment.add {f g : T → List κ → Ω → ℝ} (hf : RawMoment m P d N t f)
    (hg : RawMoment m P d N t g) :
    RawMoment m P d N t (fun s α z => f s α z + g s α z) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,fun α hn s => ?_⟩
  obtain ⟨hi,hu⟩ := h α hn s
  obtain ⟨ki,ku⟩ := k α hn s
  refine ⟨hi.add ki, ?_⟩
  rw [integral_add hi ki, mul_add, add_mul, add_mul]
  exact add_le_add hu ku

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

theorem RawScalar.square {f : T → List κ → Ω → ℝ} (hf : RawScalar m P d N t f) :
    RawMoment m P d N t (fun s α z => ‖f s α z‖ ^ 2) := by
  obtain ⟨L,_,h⟩ := hf
  refine ⟨L^2,sq_nonneg _,fun α hn s => ?_⟩
  obtain ⟨hc,hu⟩ := h α hn s
  refine ⟨Spatial.integrable_slice m (hc.norm.pow 2), ?_⟩
  have he : Exchange.size m 1 (f s α) ^ 2 = ∫ z, ‖f s α z‖ ^ 2 ∂m := by
    simpa only [Pi.one_apply, one_mul] using Exchange.size_sq (m := m) (J := 1)
      (Filter.Eventually.of_forall fun _ => zero_le_one) (f s α)
  rw [← he, ← mul_pow]
  refine (pow_le_pow_left₀
    (mul_nonneg (Exchange.weight_pos (P.pos s) (s₀ d) t α).le (Real.sqrt_nonneg _)) hu 2).trans_eq ?_
  rw [mul_pow, mul_pow, pow_two (P.μ s ^ (-(4 : ℝ)/5)), ← Real.rpow_add (P.pos s),
    show -(4 : ℝ)/5 + -4/5 = -8/5 by norm_num]

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

def rawMain (u : Column.Errors ι E) : Output ι E := (u.v,u.compat,u.k)

def rawSide (u : Column.Errors ι E) : Output ι E := (0,u.w,u.k)

def mainSquare (v : Output ι E) : ℝ :=
  ‖v.1‖^2 + Equivalence.sq v.2.1 + Equivalence.sq v.2.2

theorem mainSquare_le (v : Output ι E) :
    mainSquare v ≤ (1 + 2 * (Fintype.card ι : ℝ)) * ‖v‖ ^ 2 := by
  have hv := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) 2
  have hc := array_bound v.2.1 ((norm_fst_le v.2).trans (norm_snd_le v))
  have hk := array_bound v.2.2 ((norm_snd_le v.2).trans (norm_snd_le v))
  exact (add_le_add (add_le_add hv hc) hk).trans_eq (by ring)

theorem sideSquare_le (v : Output ι E) :
    Equivalence.sq v.2.1 ≤ (1 + 2 * (Fintype.card ι : ℝ)) * ‖v‖ ^ 2 := by
  refine le_trans ?_ (mainSquare_le v)
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans
    (le_add_of_nonneg_right (Equivalence.sq_nonnegative _))

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem output_moment (u : T → List κ → Ω → Output ι E) (D : Output ι E → ℝ)
    (hc : Continuous D) (hD : ∀ v, D v ≤ (1 + 2 * (Fintype.card ι : ℝ)) * ‖v‖ ^ 2)
    (h : ∀ i : OutIndex ι E, RawScalar m P d N t (fun s α z => coord i (u s α z))) :
    RawMoment m P d N t (fun s α z => D (u s α z)) := by
  have hm (i : OutIndex ι E) := (h i).square
  unfold RawMoment at hm
  choose C hC hu using hm
  refine ⟨basisCost ι E * ∑ i, C i,
    mul_nonneg (basisCost_nonneg ι E) (Finset.sum_nonneg fun i _ => hC i), ?_⟩
  intro α hn s
  have hc' : Continuous (u s α) := by
    have he : u s α = fun z => ∑ i, coord i (u s α z) • outVec ι E i :=
      funext fun z => reconstruct_output _
    rw [he]
    refine continuous_finset_sum _ fun i _ => ?_
    obtain ⟨_,_,hi⟩ := h i
    exact (hi α hn s).1.smul continuous_const
  have hd := Spatial.integrable_slice m (hc.comp hc')
  have hb (z : Ω) : D (u s α z) ≤ basisCost ι E * ∑ i, ‖coord i (u s α z)‖ ^ 2 := by
    rw [basisCost, mul_assoc]
    exact (hD _).trans (mul_le_mul_of_nonneg_left (output_square _) (by positivity))
  have hi (i : OutIndex ι E) := (hu i α hn s).1
  have hm' := integral_mono hd
    ((integrable_finset_sum Finset.univ (fun i _ => hi i)).const_mul (basisCost ι E)) hb
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => hi i)] at hm'
  refine ⟨hd,(mul_le_mul_of_nonneg_left hm' (sq_nonneg _)).trans ?_⟩
  rw [mul_left_comm, Finset.mul_sum, mul_assoc (basisCost ι E), mul_assoc (basisCost ι E),
    Finset.sum_mul, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hu i α hn s).2)
    (basisCost_nonneg ι E)

theorem all_measure (u : T → List κ → Ω → Column.Errors ι E)
    (hv : ∀ i : OutIndex ι E, RawScalar m P d N t (fun s α z => coord i (rawMain (u s α z))))
    (hw : ∀ i : OutIndex ι E, RawScalar m P d N t (fun s α z => coord i (rawSide (u s α z))))
    (hj : RawScalar m P d N t (fun s α z => (u s α z).j)) :
    RawMoment m P d N t (fun s α z => rawSquare (u s α z)) := by
  have hs : Continuous (fun v : Output ι E => Equivalence.sq v.2.1) :=
    continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd.fst).norm.pow 2
  have hm : Continuous (mainSquare (ι := ι) (E := E)) :=
    ((continuous_fst.norm.pow 2).add hs).add (continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd.snd).norm.pow 2)
  have h₁ := output_moment (fun s α z => rawMain (u s α z)) mainSquare hm mainSquare_le hv
  have h₂ := output_moment (fun s α z => rawSide (u s α z)) _ hs sideSquare_le hw
  have h₃ := hj.square
  simp only [Real.norm_eq_abs, sq_abs] at h₃
  exact (h₁.add h₂).add h₃

end
end Cusp.StripNorm.Frozen
