import MHDFourCusp.PressureValueBound

/-!
# The value source and the time to space exchange

Each top word with a time derivative gives two words of the same
length. Their weights are evaluated after the exchange. The bound
therefore applies to the full sum with the gain already extracted.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open StripNorm (UniformTest testedCost topWords lowPower)
open scoped ContDiff
open Cusp.Equivalence (Compare)
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}

variable {A B : ℝ}

theorem sum_mass {ι : Type} (S : Finset ι) (f : ι → Point → ℝ)
    (hf : ∀ i, b.Joint (f i)) (ht : t ∈ Icc b.start b.stop) :
    b.Joint (fun x => ∑ i ∈ S, f i x) ∧
    b.mass (fun x => ∑ i ∈ S, f i x) t = ∑ i ∈ S, b.mass (f i) t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨continuousOn_const,?_⟩
    simp [Box.mass]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hf i).add ih.1, ((hf i).mass_add ih.1 ht).trans (congrArg (_ + ·) ih.2)⟩

def vol (b : Box) (t : ℝ) := b.mass (fun _ => 1) t

def valueBudget (b : Box) (q : Chart) (N : ℕ) (A B t : ℝ) :=
  (Products.cost N A B)^2 * (vol b t + direct b q N t)

variable (h : Tube b q cut u r R D c₀)
include h

theorem local_mass (ht : t ∈ Icc b.start b.stop) (N : ℕ) :
    b.Joint (localSize b q N t) ∧
    b.mass (localSize b q N t) t = vol b t + direct b q N t := by
  have h₀ : b.Joint (fun _ => (1:ℝ)) := continuousOn_const
  obtain ⟨hj,he⟩ := sum_mass (positive N)
    (fun β x => w b q β t * raw q N β x)
    (fun β => (raw_joint h N β).const_mul _) ht
  refine ⟨h₀.add hj, (h₀.mass_add hj ht).trans ?_⟩
  rw [he]
  simp only [b.mass_const_mul]
  rfl

theorem value_mass (ht : t ∈ Icc b.start b.stop) (hn : 0 < N)
    (ha : sliceSup b q N B t) (hv : valueCost q K N A)
    (hk : b.On (fun x => state q x ∈ K)) (hα : α ∈ positive N) :
    w b q α t * b.mass (Top.valueSq q α) t ≤ valueBudget b q N A B t := by
  obtain ⟨hj,he⟩ := local_mass h ht N
  have hu := mass_at ((h.value_joint α).const_mul (w b q α t))
    (hj.const_mul ((Products.cost N A B)^2)) ht
    (fun z hz => value_bound (h.smooth t ht z hz) (h.upper t ht z hz)
      (h.clock.pos t ht) (h.mu_le_one ht) hn (ha z hz) hv (hk t ht z hz) hα)
  rw [b.mass_const_mul,b.mass_const_mul,he] at hu
  exact hu

theorem shifted_mass (ht : t ∈ Icc b.start b.stop) (hn : 0 < N)
    (ha : sliceSup b q N B t) (hv : valueCost q K N A)
    (hk : b.On (fun x => state q x ∈ K)) (hα : α ∈ topWords Index N) :
    b.mass (Top.shiftedSq b q N α t) t ≤ 2 * valueBudget b q N A B t := by
  have he : ∀ i : Fin 2, Top.weight b q N (Top.shift α i) t *
      b.mass (Top.valueSq q (Top.shift α i)) t ≤ valueBudget b q N A B t := by
    intro i
    have hh : Top.shift α i ∈ topWords Index N := StripNorm.mem_topWords.mpr
      ((Top.shift_length α i).trans (StripNorm.mem_topWords.mp hα))
    rw [← top_weight b q hh]
    exact value_mass h ht hn ha hv hk (Finset.mem_union_right _ hh)
  rw [h.mass_shifted N α ht, Fin.sum_univ_two, two_mul]
  exact add_le_add (he 0) (he 1)

theorem value_sum (ht : t ∈ Icc b.start b.stop) (hn : 0 < N)
    (ha : sliceSup b q N B t) (hv : valueCost q K N A)
    (hk : b.On (fun x => state q x ∈ K)) :
    weighted b q (positive N) (fun α => b.mass (Top.valueSq q α)) t ≤
      ((positive N).card : ℝ) * valueBudget b q N A B t := by
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ hα => value_mass h ht hn ha hv hk hα

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
