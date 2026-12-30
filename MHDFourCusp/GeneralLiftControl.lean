import MHDFourCusp.GeneralLiftAttained

/-!
# Localization of the moving graph and positive-spacing improvement

Away from the original roof only the selected family can have a
principal label. This follows from the uniform speed gap at one
background. Graphs at all smaller parameters are strictly interior
to the same actual development at the limiting parameter.
-/

set_option autoImplicit false
set_option maxHeartbeats 530000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile X α)
open PlaneFlow (Below Point Slope)
open Regional (Paths)
open scoped ContDiff

variable {b δ T₀ ξ k C A M t x u θ ε : ℝ} {i j : Family} {U : Profile}
    {R g : ℝ → ℝ}

theorem moved_point (hd : 0 < δ) (hθ : θ ∈ Ioc (1/3:ℝ) 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 2*δ) (tail : ∀ x, k ≤ |x| → g x = 0)
    (flat : ∀ x, |x-u| ≤ k → R x = T₀-δ)
    (ht : R x < t) (ht' : t < raised R g u δ θ x) :
    |x-u| ≤ k ∧ R x = T₀-δ ∧ t ∈ Ico (T₀-δ) (liftedTime T₀ δ θ) := by
  have hx : |x-u| ≤ k := by
    by_contra! hh
    rw [raised,tail _ hh.le,add_zero] at ht'
    linarith only [ht,ht',mul_le_of_le_one_left hd.le hθ.2]
  have he := flat x hx
  refine ⟨hx,he,he ▸ ht.le,ht'.trans_le ?_⟩
  rw [raised,he,liftedTime]
  have hp : 0 < θ := (by norm_num : (0:ℝ) < 1/3).trans hθ.1
  linarith only [mul_le_mul_of_nonneg_left (hg (x-u)).2 hp.le]

theorem selected (hb : b ∈ fields)
    (hd : 0 < δ) (hθ : θ ∈ Ioc (1/3:ℝ) 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 2*δ) (tail : ∀ x, k ≤ |x| → g x = 0)
    (flat : ∀ x, |x-(c b i*T₀+ξ)| ≤ k → R x = T₀-δ)
    (hξ : |ξ| ≤ M) (hl : 2*(k+C+A+2*δ+M) < T₀-δ)
    {z : Point} (ht : R z.2 < z.1)
    (ht' : z.1 < raised R g (c b i*T₀+ξ) δ θ z.2)
    (hx : |z.2-(α U j z + c b j*z.1)| ≤ C) (ha : |α U j z| ≤ A) :
    j = i ∧ z.1 ∈ Ico (T₀-δ) (liftedTime T₀ δ θ) := by
  obtain ⟨hk,_,hmem⟩ := moved_point hd hθ hg tail flat ht ht'
  refine ⟨?_,hmem⟩
  by_contra hne
  have ht₀ := (lifted_range (T₀ := T₀) hd hθ).2
  have hw : |z.1-T₀| ≤ δ := abs_le.mpr
    ⟨by linarith only [hmem.1],by linarith only [hmem.2,ht₀]⟩
  exact exclude_foreign ((abs_c i hb).le.trans (by norm_num)) hξ hw hx ha hk
    (characteristic_gap (Ne.symm hne) (background_mem hb)) (hl.trans_le hmem.1)

theorem limit_improvement {F : ℝ → ℝ → ℝ} {D H r : ℝ} {φ : ℝ → State}
    (path : Paths F D H M) (hM : 0 < M)
    (hθ : θ ∈ Icc (0:ℝ) 1) (hp : 0 < θ)
    (stop : ∀ r > (0:ℝ), (∃ V, Patch b φ ε (fun x => F θ x + r) V) → θ = 1)
    (hr : 0 < r)
    (gain : ∀ s ∈ Ico (0:ℝ) θ, ∃ V, Patch b φ ε (fun x => F s x + r) V) :
    θ = 1 := by
  let s := max 0 (θ - r/2/M)
  have hs : s ∈ Ico (0:ℝ) θ :=
    ⟨le_max_left _ _,max_lt hp (sub_lt_self _ (by positivity))⟩
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans hθ.2⟩
  have h₁ : M*(θ-s) ≤ r/2 := (le_div_iff₀' hM).mp
    (sub_le_comm.mp (show θ - r/2/M ≤ s from le_max_right _ _))
  obtain ⟨V,hV⟩ := gain s hs
  have sub (z) (hz : Below (fun x => F θ x + r/2) z) : Below (fun x => F s x + r) z := by
    have h₂ := (path.growth s hs' θ hθ hs.2.le z.2).trans h₁
    refine ⟨hz.1,hz.2.trans_le ?_⟩
    change F θ z.2 + r/2 ≤ F s z.2 + r
    linarith only [h₂]
  apply stop _ (half_pos hr)
  refine ⟨V,?_,fun x => add_pos (path.positive _ hθ x) (half_pos hr),hV.2.2.1,
    fun z hz => hV.2.2.2.1 _ (sub z hz),fun z hz => hV.2.2.2.2 _ (sub z hz)⟩
  intro x y
  rw [add_sub_add_right_eq_sub]
  exact path.slope _ hθ _ _

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.selected
#print axioms MHDFourCusp.MHD.General.limit_improvement
