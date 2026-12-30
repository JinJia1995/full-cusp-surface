import MHDFourCusp.TiltedRestart27PhysicalMap
import MHDFourCusp.GeneralStripContinuity
import MHDFourCusp.GeneralPencilStripRead
import MHDFourCusp.GeneralPencilCoreModulus

/-!
# Identification with the physical field along the varying longitudinal positions
-/
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 9800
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
open PressureWord.Top.Joint.Fiber (BranchBounds)
open scoped ContDiff

open FullAtlas (event)
open PressureWord.Top.Joint.Fiber.Roof (down down_limit down_open open_sub_closed)

variable {δ r K d₀ T t₀ X₀ : ℝ}
    {Φ : X → ℝ} {F : X → Q} {u : ℝ → ℝ → State}

set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

theorem strip_physical_at (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ →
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
        Source (d j) (q j) t₀ ε (c j) k (A j) (l j) (u j) ∧ (q j).e = e₀.scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (U₀,0) ≤ M*ε)) →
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
  obtain ⟨K,_,cost⟩ := b.core_modulus_at i hk hR₀ hH₀
  filter_upwards [cost,b.strip_read_at i hk hR₀ hH₀,small_entry M hR₀,self_mem_nhdsWithin] with ε modulus read tiny he e₀ U₀ branch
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
    obtain ⟨near,eq,_,phys⟩ := read (h j) start branch data row (fun y => (init y).trans tiny.le) z (s j) hj.1 a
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
    exact modulus (h j) start rad left right branch data row (fun y => (init y).trans tiny.le) z _ hj.1 _ hj.2 _
      (facts.1.trans_lt (by change d₀/256 < d₀; linarith only [hw])) x enough
  simpa only [sub_self,abs_zero,zero_add] using le_of_tendsto_of_tendsto gap amount fee

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.strip_physical_at
