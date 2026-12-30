import MHDFourCusp.TiltedRestart27GradientGiven
import MHDFourCusp.GeneralPencilScale
import MHDFourCusp.GeneralPencilCoreWords

/-!
# Two-sided gradient control and maximizers for an arbitrary spectral branch
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology Regional RegularCost FullBoundary
open FullAtlas (event)
open FullCover (Angles)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber (BranchBounds)
open scoped ContDiff

set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

theorem gradient_given_at (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∃ l H V : ℝ, 0 < l ∧ 0 < H ∧ 0 < V ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ →
    ∀ {P₀ : Problem 2 State} {ξ : ℕ → Space → State}
      {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {v : Development P₀}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ a x : ℝ} {z : Angles}
      {q : ℕ → Chart} {p u : ℕ → Strip.Point 2} {ρ κ c' A : ℕ → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (p j) (u j) (S j) (Y j)),
      0 < t₀ → t₀ < a →
      (∀ j, 0 < ρ j ∧ p j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, p j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c' j) k (A j) (p j) (u j) ∧ (q j).e = e₀.scaled ε ∧
        (∀ y : Icc (p j) (u j), dist ((q j).args (atLabel t₀ y)) (U₀,0) ≤ M*ε)) →
      Tendsto (fun j => t₀+S j z) along (𝓝 a) →
      Tendsto (fun j => label (Y j z)) along (𝓝 x) →
      let w := coreWidth i k b.Δ*ε^6
      (∀ t ∈ Ioo t₀ a, ∀ y, |y-x| ≤ w/64 →
        Tendsto (fun j => fderiv ℝ (d j).sol (event t y z)) along
          (𝓝 (fderiv ℝ v.sol (event t y z)))) →
      ∃ m : ℕ → ℝ → ℝ,
        let C := fun j t => (h j).longitudeAt z t (m j t)
        (∀ j, ∀ t ∈ Ico t₀ (t₀+S j z), Tube.Minimizes ((h j).spacingAt z t) (ρ j) (m j t)) ∧
        let xc := value C
        Tendsto xc (𝓝[<] a) (𝓝 x) ∧
        ∀ t ∈ Ioo t₀ a,
          let P := fun y => D db v.sol (event t y z)
          let e := (e₀.scaled ε).ℓ
          Tendsto (fun j => C j t) along (𝓝 (xc t)) ∧
          Tendsto (fun j => fderiv ℝ (d j).sol (event t (C j t) z)) along
            (𝓝 (fderiv ℝ v.sol (event t (xc t) z))) ∧
          |xc t-x| ≤ V*(a-t) ∧ |xc t-x| ≤ w/256 ∧
          ∀ y, |y-x| ≤ w/64 →
            let scale := ε*(a-t)+|y-xc t|^((2:ℝ)/3)
            e (P y) ≤ e (P (xc t)) ∧ l*ε/scale ≤ ‖P y‖ ∧ ‖P y‖ ≤ H*ε/scale := by
  obtain ⟨l,H,V,hl,hH,hV,smooth⟩ := b.pressure_scale_at i hk M hR₀ hH₀
  refine ⟨l,H,V,hl,hH,hV,?_⟩
  filter_upwards [smooth,b.core_words_at i hk M hR₀ hR₀ hH₀,small_entry M hR₀,self_mem_nhdsWithin] with ε pick words fee₀ hε e₀ U₀ branch
  change 0 < ε at hε
  intro P₀ ξ d v S Y t₀ a x z q p u ρ κ c' A h start late tests tlim xlim w fixed
  have hw : 0 < w := mul_pos (coreWidth_pos i hk b.hΔ) (pow_pos hε 6)
  let e := (e₀.scaled ε).ℓ
  let T := fun j => t₀+S j z
  let X := fun j => label (Y j z)
  have points (j : ℕ) :
      ∃ m : ℝ → ℝ,
        let C := fun t => (h j).longitudeAt z t (m t)
        (∀ t ∈ Ico t₀ (T j), Tube.Minimizes ((h j).spacingAt z t) (ρ j) (m t)) ∧
        ∀ t ∈ Ico t₀ (T j), |C t-X j| ≤ V*(T j-t) ∧ |C t-X j| < w/256 ∧
          ∀ y, |y-X j| < w/8 →
            let P := fun s => D db (d j).sol (event t s z)
            let cost := ε*(T j-t)+|y-C t|^((2:ℝ)/3)
            e (P y) ≤ e (P (C t)) ∧ l*ε ≤ cost*‖P y‖ ∧ cost*‖P y‖ ≤ H*ε := by
    obtain ⟨pos,left,right,_,_,src,row,init⟩ := tests j
    choose! m hm using pick branch (h j) start pos left right src row init z
    exact ⟨m,fun t ht => (hm t ht).1,fun t ht => (hm t ht).2⟩
  choose m centers measured using points
  let C := fun j t => (h j).longitudeAt z t (m j t)
  refine ⟨m,centers,?_⟩
  intro xc
  have live (t) (ht : t ∈ Ioo t₀ a) := tlim.eventually (lt_mem_nhds ht.2)
  have limit (t) (ht : t ∈ Ioo t₀ a) :
      let P := fun y => D db v.sol (event t y z)
      Tendsto (fun j => C j t) along (𝓝 (xc t)) ∧
      Tendsto (fun j => fderiv ℝ (d j).sol (event t (C j t) z)) along
        (𝓝 (fderiv ℝ v.sol (event t (xc t) z))) ∧
      |xc t-x| ≤ V*(a-t) ∧ |xc t-x| ≤ w/256 ∧
      ∀ y, |y-x| ≤ w/64 →
        let cost := ε*(a-t)+|y-xc t|^((2:ℝ)/3)
        e (P y) ≤ e (P (xc t)) ∧ l*ε ≤ cost*‖P y‖ ∧ cost*‖P y‖ ≤ H*ε := by
    have δ : 0 < (a-t)/2 := half_pos (sub_pos.mpr ht.2)
    obtain ⟨B,hB,paid⟩ := words _ δ U₀ (by
      intro x hx
      apply (branch.spectral (x,0) ?_).domain
      rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,dist_self]
      exact ⟨hx,hR₀.le⟩)
    exact maximum_transfer (e := e) (ε := ε) (l := l) (L := H) (V := V) hB hw
      (T := T) (X := X) tlim xlim (fixed t ht) (by
        have aft : t+(a-t)/2 < a := by linarith only [ht.2]
        filter_upwards [tlim.eventually (lt_mem_nhds aft)] with j hj y hy
        obtain ⟨pos,left,right,lo,up,src,row,init⟩ := tests j
        have now := paid (h j) start pos left right lo up branch src row (fun y => (init y).trans fee₀.le) init z t y ht.1 hj hy
        exact ⟨now.2.1,fun α hα => now.2.2.2 α (by omega)⟩)
      (fun j => C j t)
      ((live t ht).mono fun j hj => measured j t ⟨ht.1.le,hj⟩)
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have gap : Tendsto (fun t => V*(a-t)) (𝓝[<] a) (𝓝 0) := by
      simpa only [sub_self,mul_zero] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] a ≤ 𝓝 a)).const_sub a).const_mul V
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ gap
    filter_upwards [Ioo_mem_nhdsLT late] with t ht
    rw [Real.norm_eq_abs]
    exact (limit t ht).2.2.1
  intro t ht P e'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := limit t ht
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  intro y hy scale
  obtain ⟨max,low,high⟩ := h₅ y hy
  have hs : 0 < scale :=
    add_pos_of_pos_of_nonneg (mul_pos hε (sub_pos.mpr ht.2)) (Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨max,(div_le_iff₀ hs).mpr (by rw [mul_comm _ scale]; exact low),
    (le_div_iff₀ hs).mpr (by rw [mul_comm _ scale]; exact high)⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.gradient_given_at
