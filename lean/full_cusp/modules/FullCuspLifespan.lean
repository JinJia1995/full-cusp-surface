import FullCuspPeriodTop
import RightClassical

/-!
# Recovering the maximal common time

The flat cut touches somewhere and lies below every selected top.
The same physical solution therefore has classical lifespan equal
to the minimum of the new time function, in the original Cartesian
comparison class.
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullCurrent FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

open FullAtlas Chain Branch MeasureTheory

variable {c : ∀ i : Parameter δ, Cut b J i} {m : ∀ i, (c i).graph.Graph}
  {k : Cuts (Parameter δ) 2 E}

theorem flat_minimum (M : Matches b c m k.toSeparate) (hδ : 0 < δ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (narrow : 160*Plane.T w x₀*δ ≤ τ)
    (tight : τ ≤ g.shapeTol) (small : ∀ i : Parameter δ, b.ξ J i ≤ min τ 1)
    (h : k.Covered) : IsLeast (range (T h)) (c (flat hδ)).S := by
  have lower (y) : (c (flat hδ)).S ≤ T h y := by
    have h₁ := le_top h (flat hδ) y
    rw [M.top] at h₁
    exact (flat_height hδ _ _).ge.trans h₁
  refine ⟨?_,by rintro _ ⟨y,rfl⟩;exact lower y⟩
  let j := flat hδ
  obtain ⟨z,_,a,ha,zero⟩ := (c j).terminal (m j) hτ hT narrow tight (small _) 0
  let y := (0:Plane)+z
  have bound : a ∈ Icc (-k.R) k.R := by rw [M.rad];exact Ioo_subset_Icc_self ha
  have hz : k.P j 1 (k.H j y) y a = 0 := by rw [M.pos,M.top];exact zero
  have hi : T h y ≤ k.H j y := k.dominates j (pick h y) y a bound hz
  rw [M.top] at hi
  exact ⟨y,le_antisymm (hi.trans_eq (flat_height hδ _ _)) (lower _)⟩

theorem Solution.restrict {R : Y 2 → ℝ} {U : Space 2 → E} {K : Set E}
    (sol : Solution A D f J K R U) {t : ℝ} (ht : ∀ y, t ≤ R y) :
    RightRegular A D t U := by
  have sub : {x | time 2 x ∈ Ico 0 t} ⊆ below R :=
    fun _ h => ⟨h.1,h.2.trans_le (ht _)⟩
  obtain ⟨Z,hZ,dZ⟩ := sol.right
  exact ⟨Z,hZ.mono sub,fun x hx =>
    ⟨(dZ x (sub hx)).1.mono sub,(dZ x (sub hx)).2⟩⟩

variable [FiniteDimensional ℝ E]

theorem Solution.lifespan {R : Y 2 → ℝ} {U : Space 2 → E} {K : Set E}
    (sol : Solution A D f J K R U) (sys : Symmetric A D B Ω)
    (compact : IsCompact K) (safe : K ⊆ Ω)
    (period : ∀ i, Function.Periodic U (per i • e (some i.succ)))
    (Z : Chart U R) {t₀ : ℝ} (least : IsLeast (range R) t₀) :
    ClassicalLifespan per A D Ω t₀ U := by
  obtain ⟨⟨y,rfl⟩,low⟩ := least
  have lower (z) : R y ≤ R z := low (mem_range_self _)
  have pos := sol.positive y
  have flow : ClassicalFlow per A D Ω (R y) U :=
    (sol.restrict lower).flow period fun t ht =>
      ⟨K,compact,safe,fun _ hx => sol.classical.safe ⟨hx.1,(hx.2.trans_lt ht.2).trans_le (lower _)⟩⟩
  refine ⟨pos,flow,?_⟩
  intro S _ V v same
  have agree := flow.agree one_pos per_pos sys v same
  have stop : S ≤ R y := by
    by_contra! late
    obtain ⟨_,_,_,slab⟩ := v _ ⟨pos.le,late⟩
    have reg := (slab.pde (Z.contact y) (by rw [Chart.contact,time_event];exact ⟨pos,le_rfl⟩)).1
    have cont : ContinuousAt (fun p => ‖directional e (some 0) V p‖) (Z.contact y) :=
      ((reg.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt.norm
    let L := ‖directional e (some 0) V (Z.contact y)‖+1
    have lim := cont.tendsto.comp (Z.path_limit y)
    have small := lim.eventually (gt_mem_nhds (show ‖directional e (some 0) V (Z.contact y)‖ < L
      by unfold L; exact lt_add_one _))
    have large := (Z.path_blowup y).eventually (eventually_ge_atTop L)
    obtain ⟨t,lo,hi,ht⟩ := (small.and (large.and (show ∀ᶠ t in 𝓝[<] (R y),
      t ∈ Ioo 0 (R y) from Ioo_mem_nhdsLT pos))).exists
    have germ : U =ᶠ[𝓝 (Z.path y t)] V := by
      have live : time 2 (Z.path y t) ∈ Ioo 0 (R y) := by rw [Chart.path,time_event];exact ht
      filter_upwards [(time 2).continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds live)]
        with p hp using agree p (Ioo_subset_Ico_self hp) (hp.2.trans late)
    change ‖directional e (some 0) V (Z.path y t)‖ < L at lo
    unfold directional at hi
    rw [germ.fderiv_eq (𝕜 := ℝ)] at hi
    exact (not_lt.mpr hi) lo
  exact ⟨stop,fun p hp => agree p ⟨hp.1,hp.2.trans_le stop⟩ hp.2⟩

end
end Cusp.FullClock

#print axioms Cusp.FullClock.Solution.lifespan
