import MHDFourCusp.PressureVolume

/-!
# The top order estimate for each of the four branches

The constant in front of the energy is fixed before choosing the
strip, solution, lower multiplier or time. The lower volume integral
and the three collar fluxes are displayed in `unpaid`.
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

variable {P F G A S P₁ C₁ B C H₀ δ₁ : ℝ}


open PressureRows (Eigen)

def High (e : Eigen) (u : State) (r R D c₀ δ₁ G L S : ℝ) (N : ℕ) (Γ : ℝ) :=
  ∀ (q : Chart) (b : Box) (cut : ℝ → ℝ), q.e = e → Tube b q cut u r R D c₀ →
    Recovery.Small b q δ₁ → EndSigns b q G →
    ∀ ν δ c, Bounds b q cut ν δ c L →
    ∀ t ∈ Ico b.start b.stop, sliceSup b q N S t →
    ∃ d, HasDerivWithinAt (energy b q cut ν N) d (Ici t) t ∧
      d + damping b q cut ν c c₀ N t ≤
        Γ * μ b q t ^ (-(9:ℝ)/10) * augmented b q cut ν N t + unpaid b q cut ν N t

variable {e : Eigen} {i : Family} {W : Set Q} {C₀ : ℝ}

theorem high_on_range (g : Recovery.Bounds e u r R δ₁ B M H C K)
    (dom : ∀ z ∈ K, z.1 ∈ Ω)
    (w₀ : Top.Controlled e u r R D C₀) (hc : 0 ≤ C₀)
    (ge : Top.Envelope e u r H₀) (hH : 0 < H₀) (hN : Top.Large N C₀ c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) (hn : 2 ≤ N)
    (hD : 0 ≤ D) (G L : ℝ) (hS : 1 ≤ S) :
    ∃ Γ ≥ (0:ℝ), High e u r R D c₀ δ₁ G L S N Γ := by
  have hs (z) (hz : z ∈ K) := Top.form_smooth (dom z hz)
  obtain ⟨P₁,C₁,z⟩ := g.test.high_range g.compact hs none normalIndex sideIndex hD
  obtain ⟨P,hP,v⟩ := StripNorm.geoRange_exists g.compact g.test.regular D
  obtain ⟨F,hF,s⟩ := StripNorm.geoFormCost_exists g.compact g.test.regular hs D P hP
  obtain ⟨A,hv⟩ := Products.finite_cost g.compact
    (fun z hz => ValueRate.rhs_smooth (g.test.regular z hz)) N
  have hu : 1 ≤ bigBound S R G L := hS.trans (le_max_left _ _)
  obtain ⟨T,_,p⟩ := Recovery.Product.uniform N g.compact hu g.test.regular
  let Γ := priceSum N c₀ L H₀ R A S M H P F G P₁ B C D +
    volumePrice N (bigBound S R G L) T B M H C D
  refine ⟨max Γ 0,le_max_right _ _,?_⟩
  intro q b cut he h hsm hen ν δ c a t ht ha
  subst e
  have hi := Ico_subset_Icc_self ht
  obtain ⟨d,hd,hb⟩ := accounted h g a hsm w₀ hc ge hH hN hA hn v s hF z hen hv ht ha
  have ho := volume_paid h g a hen p hi hn ha hA
  refine ⟨d,hd,?_⟩
  have hx : 0 ≤ augmented b q cut ν N t := add_nonneg (vol_pos b hi) (nonneg h a N hi).1
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left Γ 0)
      (Real.rpow_pos_of_pos (h.clock.pos t hi) _).le) hx) le_rfl)
  unfold Γ
  linarith only [hb,ho]

theorem prepare (he : e.Magnetosonic i u r) (hu : u ∈ oblique) :
    ∃ w > (0:ℝ), ∃ H₀ > (0:ℝ), Top.Envelope e u w H₀ ∧
    ∀ R : ℝ, ∃ K W : Set Q, NormalRows.Region (symbols e) K W ∧
      (∀ z ∈ K, z.1 ∈ Ω) ∧
      ∃ δ₁ B M H C : ℝ, Recovery.Bounds e u w R δ₁ B M H C K ∧
      ∀ D : ℝ, 0 ≤ D → ∃ C₀ > (0:ℝ), Top.Controlled e u w R D C₀ := by
  obtain ⟨r₁,h₁,pack⟩ := Top.compact he hu
  obtain ⟨r₂,h₂,H₀,hH,env⟩ := Top.envelope he hu
  refine ⟨min r₁ r₂,lt_min h₁ h₂,H₀,hH,fun _ hw => env _ (hw.trans (min_le_right _ _)),?_⟩
  intro R
  obtain ⟨K,W,reg,domain,incl,M,H,g⟩ := pack R
  obtain ⟨δ₁,hδ,B,hB,inv⟩ := Recovery.uniform_solve reg
  have hc : ContinuousOn (fderiv ℝ (operator e)) K := fun z hz =>
    ((op_smooth (g.regular z hz)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := reg.compact.exists_bound_of_continuousOn (f := fderiv ℝ (operator e)) hc
  refine ⟨K,W,reg,domain,δ₁,B,M,H,max C 1,⟨fun hw => incl (hw.trans (min_le_left _ _)),
    reg.compact,hδ,hB,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    g,inv,fun z hz => (hC z hz).trans (le_max_left _ _)⟩,?_⟩
  intro D hD
  obtain ⟨P,CD,s⟩ := g.high_range reg.compact
    (fun z hz => Top.form_smooth (domain z hz)) none normalIndex sideIndex hD
  refine ⟨2 * StripNorm.localCost (Fin 2) M H P + CD,
    add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (StripNorm.localCost_pos _ _ _ _))
      s.flux.nonneg,?_⟩
  intro q x eq h hw hR hd hj α hn
  have hk := incl (hw.trans (min_le_left _ _)) hR
  subst e
  exact h.uniform_coefficient s g hk hd hj hn

theorem large_order (C₀ c₀ : ℝ) :
    ∃ n : ℕ, ∀ N ≥ n, Top.Large N C₀ c₀ ∧ 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3 := by
  obtain ⟨n,hn⟩ := Top.threshold C₀ c₀
  obtain ⟨m,hm⟩ := exists_nat_gt ((10:ℝ)/9 * (2 + 6/5 * Weights.s₀ 3))
  refine ⟨max n m,fun N hN => ⟨hn N ((le_max_left _ _).trans hN),?_⟩⟩
  have hm' : (m:ℝ) ≤ N := by exact_mod_cast (le_max_right n m).trans hN
  linarith only [hm,hm']

/-- The radius and range of the recovery operator are independent of
the smallest spacing of an individual strip. The order can still
depend on the branch normalization, derivative radius and rate. -/
theorem high (i : Family) (hu : u ∈ oblique) {d : ℝ} (hd : d ≠ 0) :
    ∃ e : Eigen, e.Magnetosonic i u d ∧ ∃ r > (0:ℝ), ∀ R : ℝ, ∃ δ₁ > (0:ℝ),
      ∀ D c₀ : ℝ, 0 ≤ D → ∃ n : ℕ, ∀ N ≥ n, ∀ G L S : ℝ, 1 ≤ S →
      ∃ Γ ≥ (0:ℝ), High e u r R D c₀ δ₁ G L S N Γ := by
  obtain ⟨e,he⟩ := PressureRows.Eigen.magnetosonic i hu hd
  obtain ⟨r,hr,H₀,hH,ge,pack⟩ := prepare he hu
  refine ⟨e,he,r,hr,?_⟩
  intro R
  obtain ⟨K,W,_,dom,δ₁,B,M,H,C,g,steps⟩ := pack R
  refine ⟨δ₁,g.positive,?_⟩
  intro D c₀ hD
  obtain ⟨C₀,hc,w₀⟩ := steps D hD
  obtain ⟨n,hn⟩ := large_order C₀ c₀
  refine ⟨n,?_⟩
  intro N hN G L S hS
  obtain ⟨hN,hA⟩ := hn N hN
  exact high_on_range g dom w₀ hc.le ge hH hN hA hN.1 hD G L hS

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
