import MHDFourCusp.InitialEmbedding

/-!
# Continuation of the low order bounds on an attained graph

No uniform modulus as ε tends to zero is needed. On a fixed graph
the solution's low order spatial derivatives are required to vary
uniformly in graph time. For a smooth solution with constant tails
this follows by compactness.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s : ℝ} {n N : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field}

def Low (N : ℕ) (δ : ℝ) (R : ℝ → ℝ) (θ : ℝ) (W : Field) :=
  under R θ (fun z => ∀ k, k ≤ (N+1)/2 → ∀ α : Word k, ‖spaceJet α W z‖ ≤ δ)

def TimeModulus (N : ℕ) (R : ℝ → ℝ) (θ : ℝ) (W : Field) :=
  ∀ d > (0:ℝ), ∃ h > (0:ℝ), ∀ s ∈ Icc 0 θ, ∀ t ∈ Icc 0 θ, |t-s| ≤ h →
    ∀ z ∈ cylinder, ∀ k, k ≤ (N+1)/2 → ∀ α : Word k,
      ‖spaceJet α W (push R (event t z))‖ ≤ ‖spaceJet α W (push R (event s z))‖ + d

structure Attained (N : ℕ) (R : ℝ → ℝ) (θ : ℝ) (V W : Field) : Prop where
  time : θ ∈ Icc (0:ℝ) 1
  regular : under R θ (fun z => ContDiffAt ℝ ∞ V z)
  equation : under R θ (fun z => ∀ᶠ y in 𝓝 z, SolvesAt V y)
  periods : periodic V
  variation : TimeModulus N R θ (V-W)

theorem propagate_low {δ : ℝ} (hd : 0 < δ) (ht : 0 ≤ θ) (hc : TimeModulus N R θ W)
    (hi : Low N δ R 0 W)
    (boost : ∀ s ∈ Icc 0 θ, Low N δ R s W → Low N (δ/2) R s W) :
    Low N δ R θ W := by
  obtain ⟨h,hp,hm⟩ := hc _ (half_pos hd)
  have propagate (n : ℕ) : Low N δ R (min (n*h) θ) W := by
    induction n with
    | zero => simpa [min_eq_left ht] using hi
    | succ n ih =>
      let s := min (n*h) θ
      have hs : s ∈ Icc 0 θ := ⟨le_min (by positivity) ht,min_le_right _ _⟩
      have hh := boost s hs ih
      intro t ht' z hz k hk α
      by_cases he : t ≤ s
      · exact (hh t ⟨ht'.1,he⟩ z hz k hk α).trans (half_le_self hd.le)
      have htt : t ∈ Icc 0 θ := ⟨ht'.1,ht'.2.trans (min_le_right _ _)⟩
      have h₀ := lt_of_not_ge he
      have hs' : s = n*h := min_eq_left (by
        by_contra! ht₁
        have h₂ : s = θ := min_eq_right ht₁.le
        exact he (h₂.symm ▸ htt.2))
      have h₁ := ht'.2.trans (min_le_left _ _)
      rw [Nat.cast_succ,add_mul,one_mul] at h₁
      have h₂ : |t-s| ≤ h := by
        rw [abs_of_pos (sub_pos.mpr h₀)]
        linarith only [h₁,hs']
      exact (hm s hs t htt h₂ z hz k hk α).trans (by
        linarith only [hh s ⟨hs.1,le_rfl⟩ z hz k hk α])
  obtain ⟨n,hn⟩ := exists_nat_ge (θ/h)
  simpa [min_eq_right ((div_le_iff₀ hp).mp hn)] using propagate n

theorem Attained.higher (b : Attained N R θ V W) (hN : 6 ≤ N)
    (he : 0 < ε) (hs : ε ≤ 1) (ht : s ∈ Icc 0 θ) (hl : Low N (ε^2) R s (V-W)) :
    Higher N ε R s V W := by
  have sub (t : ℝ) (h : t ∈ Icc 0 s) : t ∈ Icc 0 θ := ⟨h.1,h.2.trans ht.2⟩
  have hu := fun t h => b.regular t (sub t h)
  have hd := fun t h => b.equation t (sub t h)
  refine ⟨⟨⟨ht.1,ht.2.trans b.time.2⟩,fun t h z hz =>
    (hu t h z hz).of_le (by decide),fun t h z hz => (hd t h z hz).self_of_nhds,
    b.periods,?_,?_⟩,hu,hd,?_⟩
  · intro t h z hz
    have hh := hl t h z hz 0 (Nat.zero_le _) Fin.elim0
    rwa [spaceJet_zero] at hh
  · intro t h z hz j
    have hh := hl t h z hz 1 (by omega) (appendWord (j := 0) Fin.elim0 [j])
    rw [← step_spaceJet,spaceJet_zero] at hh
    exact hh
  · exact fun t h z hz k hk α => (hl t h z hz k hk α).trans (pow_le_one₀ he.le hs)

end MHDFourCusp.MHD.CartesianEnergy
end
