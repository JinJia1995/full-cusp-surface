import FullCuspCorollary
import FullCuspPaperTube
import FullCuspPaperHolder
import FullCuspPaperApprox
import FullCuspPaperBranch
import FullCuspPaperLabel

/-!
# Theorem 1.1. Formation of the full cusp surface

The time in the statement is the minimum of the variable contact times.
The field in the approximation assertion is the restriction of the same
field that reaches the full surface. The factor 32 is used only to fit
the prescribed interval inside the region of the uniform estimates.
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullAtlas.Cuts FullBoundary SimpleWave
open FullAtlas Branch Chain TerminalUpgrade
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ} {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ}
  {center radius τ K ν C : ℝ} {J : Init E}
  {b : FrameData g N center radius (32*τ)}

/-- The assertions about the entire contact surface and the first singular
slice have one witness s. Here t is the first time and T s.covered is the
function of the two transverse coordinates. -/
structure PaperConclusion (s : Foliation b J K (8*ν) C) (t : ℝ)
    (c : Constants) (W : Set E) (R : E × Y 2 → E × ℝ) (ρ : ℝ) (window : Windows)
    (hτ : 0 < 32*τ) (hT : 32*τ < Plane.T w x₀) (tight : 32*τ ≤ g.shapeTol)
    (lo hi r : ℝ) : Prop where
  surface : Surface s c W R ρ window hτ hT tight
  least : IsLeast (range (T s.covered)) t
  timeWindow : Plane.T w x₀ - τ/2 ≤ t ∧ t < Plane.T w x₀ + τ
  timeApprox : |t - Plane.T w x₀| ≤ c.surface * size N center radius J
  lifespan : ClassicalLifespan per A D Ω t (field s.covered)
  singular : ∀ x y, PhysicalGradientSingular (time 2)
    (spatialGradSize (field s.covered)) t (event t x y) ↔
    T s.covered y = t ∧ x = (chart s.covered).location y
  membership : ∀ x y, event (T s.covered y) x y ∈ weakUnion A D B Ω f J ↔
    x ≠ (chart s.covered).location y
  tube : s.PaperTube hτ hT tight lo hi
  branch : s.PaperBranch ρ r
  minimizer : ∀ y, ∀ u ∈ Icc (Plane.T w x₀ - τ) (T s.covered y),
    |(s.geometry hτ hT tight).A s.covered y u| < r
  holder : (s.geometry hτ hT tight).PaperHolder s.covered (Plane.T w x₀ - τ)
    (g.paperRadius/2) (g.win.m/2) C
  approximation : PaperApprox A D f N center radius t (field s.covered) Ω

/-- The amplitude radius r and the upper bound on τ precede
the choice of τ. All constants, including those for the full spacetime
profile, precede the initial data. -/
def Theorem11 (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (B : E → LocalEnergy.Form E) (Ω : Set E) (f : ℝ → E) (w : ℝ → ℝ) (x₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) : Prop :=
  ∃ (g : Setup A D B Ω f w x₀ ℓ) (r σ : ℝ)
    (R : E × Y 2 → E × ℝ) (ρ : ℝ),
    Selected A D ℓ f w x₀ R ρ ∧ 0 < r ∧ r ≤ g.win.r/2 ∧ 0 < σ ∧ σ < Plane.T w x₀ ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    ∃ (hτ : 0 < 32*τ) (hT : 32*τ < Plane.T w x₀) (tight : 32*τ ≤ g.shapeTol)
      (N₀ : ℕ), 32 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ center radius : ℝ, 0 < radius →
    ∃ (b : FrameData g N center radius (32*τ)) (W : Set E) (K ν C η : ℝ)
      (c : Constants) (window : Windows) (lo hi : ℝ),
      Uniform b W K ν C η ∧
      0 < lo ∧ 0 < hi ∧ 0 < g.paperRadius/2 ∧
      ∀ J : Init E, WeakPerturbation N per center radius J → size N center radius J ≤ η →
      ∃ (s : Foliation b J K (8*ν) C) (t : ℝ),
        PaperConclusion s t c W R ρ window hτ hT tight lo hi r

end
end Cusp.FullClock

namespace Cusp.Branch
open Set FullClock FullAtlas FullAtlas.Cuts FullBoundary SimpleWave Cartesian
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 2200000 in
theorem Symmetric.theorem_1_1 (sys : Symmetric A D B Ω)
    (prof : Profile A f w x₀ Ω) (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    Theorem11 A D B Ω f w x₀ ℓ := by
  obtain ⟨g,σ,hσ,ht,shape,run⟩ := sys.complete_cusp_with_amplitude prof ℓ unit
  obtain ⟨δ,hδ,dt,approx⟩ := sys.paper_approximation prof
  obtain ⟨R,ρ,r,sel,hr,limit,branch⟩ := g.paper_branch sys prof unit
  obtain ⟨d,hd,labels⟩ := g.paper_label r hr limit
  refine ⟨g,r,min (min (min (σ/32) g.paperTol) δ) d,R,ρ,sel,hr,limit,
    lt_min (lt_min (lt_min (by positivity) g.paperTol_pos) hδ) hd,
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt dt),?_⟩
  intro τ posτ shortAll
  obtain ⟨short,within⟩ := le_min_iff.mp shortAll
  obtain ⟨short₁,small⟩ := le_min_iff.mp short
  obtain ⟨scale,margin⟩ := le_min_iff.mp short₁
  have hτ : 0 < 32*τ := by positivity
  have scaled : 32*τ ≤ σ := by linarith only [scale]
  have hT := scaled.trans_lt ht
  have tight := scaled.trans shape
  obtain ⟨n₁,order⟩ := run (32*τ) hτ scaled
  obtain ⟨n₂,approxOrder⟩ := approx τ posτ small
  refine ⟨hτ,hT,tight,max 32 (max n₁ n₂),le_max_left _ _,?_⟩
  intro N hN center radius _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (max_le_iff.mp hN).2
  obtain ⟨b,W,K,ν,C,e,c,_,_,window,unif,_,solve⟩ := order N h₁ center radius
  obtain ⟨e',he',smooth⟩ := approxOrder N h₂ center radius
  obtain ⟨lo,hi,hlo,hhi,est⟩ := b.paper_tube hτ hT tight margin unif.chart
  obtain ⟨e₃,he₃,localBranch⟩ := branch b hτ hT tight
  -- The last two bounds control both coordinates of contact.
  -- They place the time within τ/2 and the label within r/4.
  let threshold := min (min (min e e') e₃) (min ((τ/2)/c.surface) ((r/4)/c.surface))
  have controls : Uniform b W K ν C threshold :=
    {unif with
      threshold := lt_min (lt_min (lt_min unif.threshold he') he₃)
        (lt_min (div_pos (half_pos posτ) c.surface_pos) (div_pos (by positivity) c.surface_pos))}
  refine ⟨b,W,K,ν,C,threshold,c,window,lo,hi,controls,hlo,hhi,
    half_pos g.paperRadius_pos,?_⟩
  intro J orig norm
  obtain ⟨smallData,smallContact⟩ := le_min_iff.mp norm
  obtain ⟨cost,labelCost⟩ := le_min_iff.mp smallContact
  obtain ⟨low,low₃⟩ := le_min_iff.mp smallData
  obtain ⟨low₁,low₂⟩ := le_min_iff.mp low
  obtain ⟨s,surf⟩ := solve J orig low₁
  obtain ⟨family,chartDomain⟩ := localBranch s orig low₃
  have result : Surface s c W R ρ window hτ hT tight := {surf with family := family}
  have form := surf.estimates.detailed.formation
  obtain ⟨t,least,life⟩ := form.lifespan
  have bound (y : Y 2) :
      |T s.covered y - Plane.T w x₀| ≤ c.surface * size N center radius J := by
    linarith only [form.close y, abs_nonneg ((chart s.covered).center y),
      abs_nonneg ((chart s.covered).location y - (x₀ + Plane.T w x₀ * w x₀))]
  have half : c.surface * size N center radius J ≤ τ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ c.surface_pos).mp cost
  have time : |t - Plane.T w x₀| ≤ c.surface * size N center radius J := by
    obtain ⟨y,hy⟩ := least.1
    rw [← hy]
    exact bound y
  obtain ⟨left,right⟩ := abs_le.mp (time.trans half)
  have tube := est s (fun y => (bound y).trans half)
  have centered (y : Y 2) : |(chart s.covered).center y| ≤ r/4 := by
    have boundLabel : c.surface * size N center radius J ≤ r/4 := by
      rw [mul_comm]
      exact (le_div_iff₀ c.surface_pos).mp labelCost
    linarith only [form.close y, boundLabel, abs_nonneg (T s.covered y - Plane.T w x₀),
      abs_nonneg ((chart s.covered).location y - (x₀ + Plane.T w x₀ * w x₀))]
  exact ⟨s,t,result,least,⟨by linarith only [left],by linarith only [right,posτ]⟩,
    time,life,surf.first t least,surf.weak.membership form.solution.positive,tube,chartDomain,
    labels s hτ hT tight tube within (fun y => (bound y).trans half) centered,
    s.paper_holder hτ hT tight tube.near (half_lt_self g.paperRadius_pos),
    smooth J orig low₂ t (field s.covered) life form.solution.trace⟩

end
end Cusp.Branch

#print axioms Cusp.Branch.Symmetric.theorem_1_1
