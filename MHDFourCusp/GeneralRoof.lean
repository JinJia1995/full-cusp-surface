import MHDFourCusp.GeneralControl

/-!
# One broad graph for the corrected times of all four families

The height order is arbitrary. The scaled profiles are continuous
even at ε = 0. Compactness supplies the same plateau radius and the
same amplitude threshold at every initial profile in the family.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Localization

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]

theorem uniform_lt {f g : ℝ × A → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p, f (0,p) < g (0,p)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p, f (ε,p) < g (ε,p) := by
  have hh : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ p ∈ (univ : Set A), f (ε,p) < g (ε,p) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun ε p => f (ε,p) < g (ε,p))
    exact fun p _ => hf.continuousAt.eventually_lt hg.continuousAt (h p)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with ε he
  exact fun p => he p (mem_univ _)

private theorem graph_aux (d : A → Family → Profile) {η : ℝ} (hη : 0 < η)
    (ht : ∀ i, Continuous fun p => (d p i).τ) (hc : ∀ i, Continuous fun p => (d p i).c)
    (hσ : ∀ i, Continuous fun p => (d p i).σ) (hξ : ∀ i, Continuous fun p => (d p i).ξ)
    (hm : ∀ i p, η ≤ (d p i).τ ∧ (d p i).τ ≤ 1/η)
    (hg : ∀ i j, i ≠ j → ∀ p, 2*|(d p i).τ-(d p j).τ| + η ≤
      |(d p i).c*(d p i).τ-(d p j).c*(d p j).τ|) (δ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p, ∃ R, PlaneRoof.Graph
      (fun i => (d p i).time ε - δ) (fun i => (d p i).position ε)
      (η/2/ε) ((2/η)/ε) (η/4/2/ε) R ∧ Cauchy.Admissible (fun x _ => R x) := by
  letI : Nonempty Family := ⟨.leftFast⟩
  let T (i : Family) (z : ℝ × A) :=
    (d z.2 i).τ + z.1 * ((d z.2 i).σ - δ)
  let X (i : Family) (z : ℝ × A) :=
    (d z.2 i).c * (d z.2 i).τ + z.1 * ((d z.2 i).c * (d z.2 i).σ + (d z.2 i).ξ)
  have hT (i : Family) : Continuous (T i) :=
    ((ht i).comp continuous_snd).add
      (continuous_fst.mul (((hσ i).comp continuous_snd).sub continuous_const))
  have hX (i : Family) : Continuous (X i) :=
    (((hc i).mul (ht i)).comp continuous_snd).add
      (continuous_fst.mul ((((hc i).mul (hσ i)).add (hξ i)).comp continuous_snd))
  have hlow : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i p, η/2 < T i (ε,p) := by
    apply eventually_all.mpr
    intro i
    exact uniform_lt (continuous_const (y := η/2)) (hT i) fun p => by
      simp only [T,zero_mul,add_zero]
      exact (half_lt_self hη).trans_le (hm i p).1
  have hhigh : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i p, T i (ε,p) < 2/η := by
    apply eventually_all.mpr
    intro i
    exact uniform_lt (hT i) (continuous_const (y := 2/η)) fun p => by
      simp only [T,zero_mul,add_zero]
      exact (hm i p).2.trans_lt (div_lt_div_of_pos_right one_lt_two hη)
  have hgap : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, ∀ _ : i ≠ j, ∀ p,
      2 * |T i (ε,p)-T j (ε,p)| + 2*(η/4) < |X i (ε,p)-X j (ε,p)| := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have hh := uniform_lt
      (((continuous_const (y := (2:ℝ))).mul ((hT i).sub (hT j)).abs).add
        (continuous_const (y := 2*(η/4))))
      ((hX i).sub (hX j)).abs fun p => by
        simp only [T,X,zero_mul,add_zero]
        linarith only [hg i j hij p,hη]
    exact hh.mono fun _ he _ => he
  filter_upwards [hlow,hhigh,hgap,self_mem_nhdsWithin] with ε hl hu hg he
  change 0 < ε at he
  intro p
  obtain ⟨R,hR⟩ := PlaneRoof.smooth_graph
    (T := fun i => T i (ε,p)) (X := fun i => X i (ε,p))
    (show 0 < η/4 by positivity) (fun i j hij => hg i j hij p)
    (fun i => (hl i p).le) (fun i => (hu i p).le)
  have h := hR.rescale he
  have h₁ : (fun i => T i (ε,p)/ε) = fun i => (d p i).time ε - δ := by
    funext i
    simp only [T,add_div,mul_div_cancel_left₀ _ he.ne',Profile.time]
    ring
  have h₂ : (fun i => X i (ε,p)/ε) = fun i => (d p i).position ε := by
    funext i
    simp only [X,add_div,mul_div_cancel_left₀ _ he.ne',Profile.position,Profile.time]
    ring
  rw [h₁,h₂] at h
  exact ⟨_,h,h.admissible (by positivity)⟩

variable {b : A → ℝ} {φ : A → ℝ → State} {a τ : A → Family → ℝ}
    {D : ℝ} {S : Set ℝ}

theorem corrected_graph (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hs : ∀ p x, D < |x| → φ p x = 0)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hS : IsCompact S) (hv : Convex ℝ S) (hi : Icc (-D) D ⊆ S) :
    let d := fun p i => timingData (hb p) (hm p) i
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧
      (∀ i p, (d p i).Control S η K ∧ η ≤ (d p i).k) ∧
      ∀ δ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p, ∃ R, PlaneRoof.Graph
        (fun i => (d p i).time ε - δ) (fun i => (d p i).position ε)
        (η/2/ε) ((2/η)/ε) (η/4/2/ε) R ∧ Cauchy.Admissible (fun x _ => R x) := by
  intro d
  obtain ⟨η,K,hη,hK,h⟩ := control hb hc hs hm hf hS hv hi
  have H := timing_continuous hb hc hs hm hf
  exact ⟨η,K,hη,hK,fun i p => ⟨(h i p).1,(h i p).2.1⟩,
    graph_aux d hη (fun i => (H i).1) (fun i => (H i).2.1)
      (fun i => (H i).2.2.1) (fun i => (H i).2.2.2.1)
      (fun i p => ⟨(h i p).2.2.1,(h i p).2.2.2.1⟩)
      (fun i j hij p => (h i p).2.2.2.2 j hij)⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.corrected_graph
