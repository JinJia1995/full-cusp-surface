import MHDFourCusp.TiltedRestart27TubeMap
import MHDFourCusp.GeneralStripWeights
import MHDFourCusp.GeneralPencilStripRead

/-!
# Passage to the limiting moving minimum inside the true pressure strip
-/
set_option autoImplicit false
set_option maxHeartbeats 930000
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

open PressureWord.Top.Joint.Fiber (tubeLow tubeHigh tubeLow_pos tubeHigh_pos)
open Tube (Labels Minimizes Slice)

set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

theorem strip_tube_at (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ →
    ∀ {ξ : ℕ → Space → State} {d : ∀ j : ℕ, Development (perturbedProblem ε (ξ j))}
      {q : ℕ → Chart} {l u : ℕ → Strip.Point 2} {ρ κ c A : ℕ → ℝ}
      {S : ℕ → Angles → ℝ} {Y : ℕ → Angles → Point} {t₀ : ℝ} {T : Angles → ℝ}
      (h : ∀ j : ℕ, CenteredPencil (d j) (q j) t₀ i ε (κ j) b (l j) (u j) (S j) (Y j)),
      0 < t₀ →
      (∀ j, 0 < ρ j ∧ l j 0 = -ρ j ∧ u j 0 = ρ j ∧
        (∀ g : Fin 2, l j g.succ = 0) ∧ (∀ g : Fin 2, u j g.succ = 2*Real.pi) ∧
        Source (d j) (q j) t₀ ε (c j) k (A j) (l j) (u j) ∧ (q j).e = e₀.scaled ε ∧
        (∀ y : Icc (l j) (u j), dist ((q j).args (atLabel t₀ y)) (U₀,0) ≤ M*ε)) →
      (∀ z, t₀+ε^50/2 ≤ T z) →
      (∀ z, Tendsto (fun j => t₀+S j z) along (𝓝 (T z))) →
      let r := ε^8
      let δ := ε^50/16
      let W := closedStrip (-r) r δ
      let φ := fun j => attach (S j) (h j).position
      let f := fun j => attach (S j) (h j).field
      let a := fun j => (h j).label
      let Φ := value φ
      let F := value f
      let L := value a
      ContinuousOn F W →
      (∀ y ∈ W, ∀ v : ℕ → X, Tendsto v along (𝓝[W] y) →
        Tendsto (fun j => φ j (v j)) along (𝓝 (Φ y)) ∧
        Tendsto (fun j => f j (v j)) along (𝓝 (F y))) →
      (∀ z, |L z| ≤ ε^25 ∧ Tendsto (fun j => a j z) along (𝓝 (L z))) →
      ∀ z (N : ℕ → ℝ → ℝ),
      (∀ j, ∀ t ∈ Ico t₀ (t₀+S j z), Tube.Minimizes ((h j).spacingAt z t) (ρ j) (N j t)) →
      let J := fun t y => (F (t-T z,z,y)).2.1.1
      let D := fun t y => Φ (t-T z,z,y)
      let m := value N
      let xc := value (fun j t => (h j).longitudeAt z t (N j t))
      Tendsto m (𝓝[<] (T z)) (𝓝 (L z)) ∧
      ∀ t ∈ Ioo (T z-δ) (T z),
        |m t| ≤ r/4 ∧
        Tube.Slice (J t) (r/2) (tubeLow i k) (tubeHigh i b) (ε*(T z-t)) (L z) ∧
        Tube.Minimizes (J t) (r/2) (m t) ∧
        Tendsto (fun j => N j t) along (𝓝 (m t)) ∧ xc t = D t (m t) := by
  have hc := tubeLow_pos i hk
  have hC := tubeHigh_pos i b
  filter_upwards [inner_slices_at b i hk M hR₀ hH₀,small_entry M hR₀,b.strip_read_at i hk hR₀ hH₀,inner_radius hc hC b.hΔ]
    with ε prices init₀ read small e₀ U₀ branch
  obtain ⟨he,_,tiny,_⟩ := small
  intro ξ d q l u ρ κ c A S Y t₀ T h start src time clocks
  intro r δ W φ f a Φ F L sf limits labels z N lowest J D m xc
  have hr : 0 < r := pow_pos he 8
  have hδ : 0 < δ := by unfold δ; positivity
  let T' := fun j => t₀+S j z
  have slices (t) (ht : t ∈ Ioo (T z-δ) (T z)) :
      |m t| ≤ r/4 ∧
      Tube.Slice (J t) (r/2) (tubeLow i k) (tubeHigh i b) (ε*(T z-t)) (L z) ∧
      Tube.Minimizes (J t) (r/2) (m t) ∧
      Tendsto (fun j => N j t) along (𝓝 (m t)) ∧ xc t = D t (m t) := by
    have live : ∀ᶠ j in along, t ∈ Ico t₀ (T' j) := by
      have le := ht.1
      unfold δ at le
      have early : t₀ < t := by linarith only [time z,pow_pos he 50,le]
      exact ((clocks z).eventually (lt_mem_nhds ht.2)).mono fun _ hj => ⟨early.le,hj⟩
    have height : t-T z ∈ Ioc (-δ) 0 :=
      ⟨by linarith only [ht.1],(sub_neg.mpr ht.2).le⟩
    have inside {x : ℝ} (hx : x ∈ Labels (r/2)) : (t-T z,z,x) ∈ W :=
      ⟨height,half_radius hr hx⟩
    have cont : ContinuousOn (J t) (Labels (r/2)) := by
      have p : Continuous (fun x : ℝ => ((t-T z,z,x) : X)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      exact (sf.comp p.continuousOn (fun _ hx => inside hx)).snd.fst.fst
    let Q := fun j => (h j).spacingAt z t
    let P := fun j => (h j).longitudeAt z t
    have bounds : ∀ᶠ j in along, |N j t| ≤ r/4 ∧ r ≤ ρ j ∧
        Slice (Q j) (ρ j) (tubeLow i k) (tubeHigh i b) (ε*(T' j-t)) (a j z) ∧
        Minimizes (Q j) (ρ j) (N j t) := by
      filter_upwards [live] with j hj
      obtain ⟨rad,left,right,_,_,data,row,init⟩ := src j
      have hm := lowest j t hj
      obtain ⟨_,small',width,slice⟩ := prices branch (h j) rad left right data row init z t hj _ hm
      exact ⟨small',width,slice,hm⟩
    have diag (x) (hx : x ∈ Labels (r/2)) (p : ℕ → ℝ)
        (hp : Tendsto p along (𝓝[Labels (r/2)] x)) :
        Tendsto (fun j => Q j (p j)) along (𝓝 (J t x)) ∧
        Tendsto (fun j => P j (p j)) along (𝓝 (D t x)) := by
      let seq := fun j => ((t-T' j,z,p j) : X)
      have stay := hp.eventually eventually_mem_nhdsWithin
      have rising := (clocks z).const_sub t
      have approach : Tendsto seq along (𝓝[W] (t-T z,z,x)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨rising.prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds (hp.mono_right nhdsWithin_le_nhds)),?_⟩
        filter_upwards [stay,rising.eventually (lt_mem_nhds height.1),live] with j mem below now
        exact ⟨⟨below,(sub_neg.mpr now.2).le⟩,half_radius hr mem⟩
      obtain ⟨xlim,flim⟩ := limits _ (inside hx) seq approach
      have exacts : ∀ᶠ j in along, φ j (seq j) = P j (p j) ∧
          (f j (seq j)).2.1.1 = Q j (p j) := by
        filter_upwards [stay,live] with j mem now
        obtain ⟨_,_,_,_,_,data,row,init⟩ := src j
        obtain ⟨_,ex,ef,_⟩ :=
          read (h j) start branch data row (fun y => (init y).trans init₀.le) z t now _ (Ioo_subset_Icc_self (half_radius hr mem))
        exact ⟨ex,ef⟩
      exact ⟨flim.snd_nhds.fst_nhds.fst_nhds.congr' (exacts.mono fun _ h => h.2),
        xlim.congr' (exacts.mono fun _ h => h.1)⟩
    obtain ⟨hm,paid,minimal,tm,tx⟩ :=
      slice_limit hr hc hC he ht.2 ((labels z).1.trans tiny) (labels z).2 (clocks z) cont bounds diag
    exact ⟨hm,paid,minimal,tm,tx.limUnder_eq⟩
  refine ⟨label_limit hδ (f := J) (r := r/2) (c := tubeLow i k) (C := tubeHigh i b)
    (ε := ε) (fun t ht => ⟨(slices t ht).2.1,(slices t ht).2.2.1⟩),slices⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.strip_tube_at
