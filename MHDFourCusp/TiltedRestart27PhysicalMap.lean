import MHDFourCusp.TiltedRestart27StripRead
import MHDFourCusp.TiltedRestart27Limit
import MHDFourCusp.TiltedRestart27Interchange

/-!
# Identify the pressure-coordinate limits on the actual physical solution

Convergence at points of a fixed physical column suffices. Regular
solutions can be sampled at their own clocks and their own physical
abscissae by the cubic modulus. With the limiting longitude fixed,
the same estimate identifies the upper trace on the entire strip.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open FullAtlas (event)
open PressureWord.Top.Joint.Fiber.Roof (down down_limit down_open open_sub_closed)

variable {δ r K d₀ T t₀ X₀ : ℝ}
    {Φ : X → ℝ} {F : X → Q} {u : ℝ → ℝ → State}

theorem strip_placement (z : Angles) (v : ℝ) (hδ : 0 < δ)
    (hl : v ∈ Ioo (-r) r)
    (reg : ContinuousOn Φ (closedStrip (-r) r δ))
    (state : ContinuousOn F (closedStrip (-r) r δ))
    (hw : 0 < d₀)
    (place : ∀ e ∈ Ioo (-δ) 0, |Φ (e,z,v)-X₀| ≤ d₀/256 ∧
      ∀ x, |x-X₀| ≤ d₀/64 →
        ‖(F (e,z,v)).1-u (T+e) x‖^3 ≤ K*|Φ (e,z,v)-x|) :
    (∀ e ∈ Ioo (-δ) 0, |Φ (e,z,v)-X₀| ≤ d₀/256 ∧
      (F (e,z,v)).1 = u (T+e) (Φ (e,z,v))) ∧
    |Φ (0,z,v)-X₀| ≤ d₀/256 ∧
    Tendsto (fun t => u t (Φ (0,z,v))) (𝓝[<] T) (𝓝 (F (0,z,v)).1) := by
  constructor
  · intro e he
    obtain ⟨loc,fee⟩ := place e he
    have bound := fee _ (loc.trans (by linarith only [hw]))
    rw [sub_self,abs_zero,mul_zero] at bound
    exact ⟨loc,sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (le_of_not_gt fun pos => not_lt_of_ge bound (pow_pos pos _)) (norm_nonneg _)))⟩
  let y := ((0,z,v) : X)
  have hy : y ∈ closedStrip (-r) r δ := ⟨⟨neg_lt_zero.mpr hδ,le_rfl⟩,hl⟩
  have move : Tendsto (fun t => ((t-T,z,v) : X)) (𝓝[<] T)
      (𝓝[closedStrip (-r) r δ] y) := by
    have start : Tendsto (fun t => t-T) (𝓝[<] T) (𝓝 0) := by
      simpa only [sub_self] using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] T ≤ 𝓝 T)).sub_const T)
    refine tendsto_nhdsWithin_iff.mpr ⟨start.prodMk_nhds tendsto_const_nhds,?_⟩
    filter_upwards [start.eventually (lt_mem_nhds (neg_lt_zero.mpr hδ)),self_mem_nhdsWithin]
      with t ht below
    exact ⟨⟨ht,(sub_neg.mpr (show t < T from below)).le⟩,hl⟩
  have late : ∀ᶠ t in 𝓝[<] T, t-T ∈ Ioo (-δ) 0 := by
    filter_upwards [move.eventually eventually_mem_nhdsWithin,self_mem_nhdsWithin] with t ht below
    exact ⟨ht.1.1,sub_neg.mpr below⟩
  have loc : Tendsto (fun t => Φ (t-T,z,v)) (𝓝[<] T) (𝓝 (Φ y)) :=
    (reg y hy).tendsto.comp move
  have inside : |Φ y-X₀| ≤ d₀/256 :=
    le_of_tendsto (loc.sub_const X₀).abs (late.mono fun t ht => (place _ ht).1)
  refine ⟨inside,?_⟩
  have low := ((state y hy).tendsto.comp move).fst_nhds
  have gap : Tendsto (fun t => K*|Φ (t-T,z,v)-Φ y|) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using (loc.sub_const (Φ y)).abs.const_mul K
  have negligible : Tendsto (fun t => u t (Φ y) - (F (t-T,z,v)).1)
      (𝓝[<] T) (𝓝 0) := by
    refine tendsto_of_cube ?_ gap
    filter_upwards [late] with t ht
    have bound := (place _ ht).2 _ (inside.trans (by linarith only [hw]))
    rw [sub_zero,norm_sub_rev]
    rwa [show T+(t-T)=t by ring] at bound
  have combined := negligible.add low
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using combined

theorem strip_physical (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {P₀ : Problem 2 State} {ξ : ℕ → Space → State}
      {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {v : Development P₀}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c A : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point}
      {t₀ : ℝ} {T X₀ : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c j) k (A j) (l j) (u j) ∧ (q j).e = (fixedEigen i).scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε)) →
      (∀ z, t₀+ε^50/2 ≤ T z) →
      (∀ z, Tendsto (fun j => t₀+S j z) along (𝓝 (T z))) →
      (∀ z, Tendsto (fun j => label (Y j z)) along (𝓝 (X₀ z))) →
      let d₀ := coreWidth i k b.Δ*ε^6
      let r := ε^8
      let δ := ε^50/16
      let W := closedStrip (-r) r δ
      let φ := fun j => attach (S j) (h j).position
      let f := fun j => attach (S j) (h j).field
      let Φ := value φ
      let F := value f
      ContinuousOn Φ W → ContinuousOn F W →
      (∀ y ∈ W, Tendsto (fun j => φ j y) along (𝓝 (Φ y)) ∧
        Tendsto (fun j => f j y) along (𝓝 (F y))) →
      (∀ z, ∀ x, |x-X₀ z| ≤ d₀/64 → ∀ t ∈ Ioo t₀ (T z),
        Tendsto (fun j => (d j).sol (event t x z)) along (𝓝 (v.sol (event t x z)))) →
      ∀ z, ∀ a ∈ Ioo (-r) r,
        (∀ e ∈ Ioo (-δ) 0, |Φ (e,z,a)-X₀ z| ≤ d₀/256 ∧
          (F (e,z,a)).1 = v.sol (event (T z+e) (Φ (e,z,a)) z)) ∧
        |Φ (0,z,a)-X₀ z| ≤ d₀/256 ∧
        Tendsto (fun t => v.sol (event t (Φ (0,z,a)) z))
          (𝓝[<] (T z)) (𝓝 (F (0,z,a)).1) := by
  obtain ⟨K,_,cost⟩ := b.core_modulus i hk M
  filter_upwards [cost,b.strip_read i hk M,self_mem_nhdsWithin] with ε modulus read he
  change 0 < ε at he
  intro P₀ ξ d v q l u ρ κ c A S Y t₀ T X₀ h start src time clock location
  intro d₀ r δ W φ f Φ F reg state conv physical z a ha
  have hδ : 0 < δ := by unfold δ; positivity
  have hw : 0 < d₀ := mul_pos (coreWidth_pos i hk b.hΔ) (pow_pos he 6)
  refine strip_placement (u := fun t x => v.sol (event t x z)) (K := K)
    z a hδ ha reg state hw ?_
  intro e he'
  let y := ((e,z,a) : X)
  let t := T z+e
  let T' := fun j => t₀+S j z
  let s := fun j => T' j+e
  have hy : y ∈ W := ⟨Ioo_subset_Ioc_self he',ha⟩
  obtain ⟨px,pf⟩ := conv y hy
  have live : t ∈ Ioo t₀ (T z) := by
    dsimp only [t]
    have small := he'.1
    unfold δ at small
    exact ⟨by linarith only [small,time z,pow_pos he 50],add_lt_of_neg_right _ he'.2⟩
  have move : Tendsto s along (𝓝 t) := (clock z).add_const e
  have active : ∀ᶠ j in along, s j ∈ Ico t₀ (T' j) ∧ t ∈ Ico t₀ (T' j) := by
    filter_upwards [move.eventually (lt_mem_nhds live.1),(clock z).eventually (lt_mem_nhds live.2)]
      with j hj late
    exact ⟨⟨hj.le,add_lt_of_neg_right _ he'.2⟩,live.1.le,late⟩
  have run : ∀ᶠ j in along, |φ j y-label (Y j z)| ≤ d₀/256 ∧
      (f j y).1 = (d j).sol (event (s j) (φ j y) z) := by
    filter_upwards [active] with j hj
    obtain ⟨_,_,_,_,_,data,row,init⟩ := src j
    obtain ⟨near,eq,_,phys⟩ := read (h j) start data row init z (s j) hj.1 a
      (Ioo_subset_Icc_self ha)
    have stamp : s j-(t₀+S j z)=e := add_sub_cancel_left _ _
    rw [stamp] at eq phys
    have pos : φ j y = (h j).longitudeAt z (s j) a := eq
    rw [pos]
    exact ⟨near,phys⟩
  refine ⟨le_of_tendsto (px.sub (location z)).abs (run.mono fun j hj => hj.1),?_⟩
  intro x hx
  have room : ∀ᶠ j in along, |x-label (Y j z)| < d₀ :=
    (location z).const_sub x |>.abs |>.eventually (gt_mem_nhds
      (hx.trans_lt (by change d₀/64 < d₀; linarith only [hw])))
  have amount := (((move.sub_const t).abs.add (px.sub_const x).abs).const_mul K)
  have gap := (pf.fst_nhds.sub (physical z x hx t live)).norm.pow 3
  have fee : ∀ᶠ j in along, ‖(f j y).1 - (d j).sol (event t x z)‖^3 ≤
      K*(|s j-t|+|φ j y-x|) := by
    filter_upwards [active,room,run] with j hj enough facts
    obtain ⟨rad,left,right,_,_,data,row,init⟩ := src j
    rw [facts.2]
    exact modulus (h j) start rad left right data row init z _ hj.1 _ hj.2 _
      (facts.1.trans_lt (by change d₀/256 < d₀; linarith only [hw])) x enough
  simpa only [sub_self,abs_zero,zero_add] using le_of_tendsto_of_tendsto gap amount fee

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.strip_physical
