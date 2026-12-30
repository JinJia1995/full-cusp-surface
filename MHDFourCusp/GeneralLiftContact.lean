import MHDFourCusp.GeneralLiftControl

/-!
# Continuation up to the first possible zero at a single lifted plateau

Only the uniform estimates for the genuine input data enter the
positive-spacing restart. Motion above the old roof is controlled
by the selected principal interval of the limiting field itself.
-/

set_option autoImplicit false
set_option maxHeartbeats 810000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile Background X α)
open PlaneFlow (Point Below Slope)
open Interaction (spacing)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {D A s L δ : ℝ}

theorem last_at_center (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (h : ∀ p, PlaneProfile (φ p)) (hf : ∀ n, Continuous (jet h n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D*17 < A) (ht : 4*A < s) (hl : 0 ≤ L) (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p i T₀ ξ C M k m R g,
      0 < m → ContDiff ℝ ∞ R → Slope R → (∀ x, δ < R x) →
      (∀ x, R x + 2*δ ≤ L/ε) → (∃ d l : ℝ, ∀ x, d ≤ |x| → R x = l) →
      (∀ x, |x-(c (b p) i*T₀+ξ)| ≤ k → R x = T₀-δ) →
      ContDiff ℝ ∞ g → Slope g → (∀ x, 0 ≤ g x ∧ g x ≤ 2*δ) →
      (∀ x, k ≤ |x| → g x = 0) →
      |ξ| ≤ M → 2*(k+C+A+2*δ+M) < T₀-δ →
      Reached (b p) (φ p) ε R →
      (∀ T U, Patch (b p) (φ p) ε T U → ∀ z, Below T z → s ≤ z.1 → z.1 ≤ R z.2 →
        ∀ j, |α U j z| ≤ A → m ≤ Bootstrap.J (X U) (α U) j z) →
      (∀ T U, Patch (b p) (φ p) ε T U → ∀ z, Below T z → z.1 ≤ L/ε → ∀ j,
        |z.2-(α U j z + c (b p) j*z.1)| ≤ C) →
      ∃ θ ∈ Ioc (1/3:ℝ) 1,
        let F := raised R g (c (b p) i*T₀+ξ) δ θ
        Slope F ∧ (∀ x, 0 < F x) ∧ (∀ x, F x ≤ L/ε) ∧
        (∀ z, Below F z → covered (b p) (φ p) ε z) ∧
        ∀ U, Patch (b p) (φ p) ε F U → ∀ d > (0:ℝ),
          (∀ q ∈ Ico (T₀-δ) (liftedTime T₀ δ θ) ×ˢ Icc (-A) A,
            d ≤ spacing (X U i) q) → T₀+δ ≤ liftedTime T₀ δ θ := by
  filter_upwards [graph_gain hb hc h hf hd hs ha ht hl] with ε gain
  intro p i T₀ ξ C M k m R g hm sm slope pos cap tail flat smooth gs gb gt hξ late reach low band
  let F := raised R g (c (b p) i*T₀+ξ) δ
  have nonneg (x) := (gb x).1
  obtain ⟨B,H,Q,hH,hQ,path⟩ := raised_paths sm slope pos tail flat hδ smooth gs nonneg gt
  have upper (r) (hr : r ∈ Icc (0:ℝ) 1) (x) : F r x ≤ L/ε :=
    (raised_upper hδ gb hr.2 R _ x).trans (cap x)
  have start : ∃ t ∈ Icc (0:ℝ) 1, 1/3 < t ∧ Reached (b p) (φ p) ε (F t) := by
    have h₁ : (1/3:ℝ) ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
    have h₂ := Ico_subset_Icc_self h₁
    have below (x) : F (1/3) x ≤ R x := raised_start (fun y => (gb y).2) _ _ x
    obtain ⟨r,hr,step⟩ := gain p F B H Q m hH.le hm path
    obtain ⟨T,U,hU,above⟩ := reach
    have inside (x) := (below x).trans_lt (above x)
    obtain ⟨V,hV,_⟩ := step _ h₂ (upper _ h₂) T U hU inside
      (fun x ht => low T U hU _ ⟨(path.positive _ h₂ x).le,inside x⟩ ht (below x))
    exact step_after path hQ h₁ hr ⟨V,hV⟩
  obtain ⟨θ,hθ,cover,stop⟩ := limiting_graph path hQ start
  have hθ' : θ ∈ Icc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ) ≤ 1/3).trans hθ.1.le,hθ.2⟩
  refine ⟨θ,hθ,path.slope θ hθ',path.positive θ hθ',upper θ hθ',cover,?_⟩
  intro U hU d hd' bound
  obtain ⟨r,hr,step⟩ := gain p F B H Q (min m d) hH.le (lt_min hm hd') path
  have next (v) (hv : v ∈ Ico (0:ℝ) θ) :
      ∃ V, Patch (b p) (φ p) ε (fun x => F v x + r) V := by
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hv.1,hv.2.le.trans hθ.2⟩
    have inside (x) : F v x < F θ x := raised_strict hδ nonneg hv.2 x
    have enough (x) (h₁ : s ≤ F v x) (j) (hj : |α U j (F v x,x)| ≤ A) :
        min m d ≤ Bootstrap.J (X U) (α U) j (F v x,x) := by
      let z := (F v x,x)
      have hz : Below (F θ) z := ⟨(path.positive _ hv' x).le,inside x⟩
      rcases le_or_gt (F v x) (R x) with hx|hx
      · exact (min_le_left _ _).trans (low _ _ hU z hz h₁ hx j hj)
      obtain ⟨he,ht'⟩ := selected (hb p) hδ hθ gb gt flat hξ late
        (z := z) hx (inside x) (band _ _ hU z hz (upper v hv' x) j) hj
      subst j
      exact (min_le_right _ _).trans (bound (z.1,α U i z) ⟨ht',abs_le.mp hj⟩)
    obtain ⟨V,hV,_⟩ := step _ hv' (upper _ hv') _ _ hU inside enough
    exact ⟨V,hV⟩
  have hp := (by norm_num : (0:ℝ) < 1/3).trans hθ.1
  have done₁ := limit_improvement path hQ hθ' hp stop hr next
  rw [done₁,liftedTime]
  linarith

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.last_at_center
