import MHDFourCusp.TiltedJointPackedSlab

/-!
# Terminal traces and a fixed contact label from packed trial integrals

The spacing, speed and minimum below are components of one field, not
independent data. Integrals are requested only on trial prefixes, with
the same clock as in the joint energy estimate. No smoothness or value
of the field is used at the terminal time.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Cusp.Cell Set Filter Topology MeasureTheory
open MaterialShrink (samples packed normalUnits trace_of_drift packed_window smooth_on_slice)
open scoped ContDiff

variable {X D κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Fintype κ] [DecidableEq κ]

/-- The mass of the literal sum, without a pointwise comparison
hypothesis or a separate integral estimate for each mixed word. -/
def PaidSlice (a b : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D) (e : κ → D)
    (t : κ) (f : D → Frame.Q (Fin 2) X) (q : List κ → D → ℝ) (N : ℕ)
    (ε E s : ℝ) : Prop :=
  let m := packedMin a b L e t f
  let d := fun y : Icc a b => packed e t f (fun x => (f x).2.1.1) q ε (m s) N
    (s • e t + L y.val)
  Integrable d (cellVolume a b) ∧ (∫ y, d y ∂cellVolume a b) ≤ E

theorem packed_last (A B : Strip.Point 2) (L : Strip.Point 2 →L[ℝ] D)
    (e : κ → D) (t : κ) (p : Fin 3 → κ)
    (hspace : ∀ i, p i ≠ t) (hL : ∀ i, L (Pi.single i 1) = e (p i))
    (E Δ P B₀ K : ℝ) (hd : 0 < Δ) (hp : 0 < P) (hB : 0 ≤ B₀) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ a b : Strip.Point 2, Icc a b ⊆ Icc A B → (∀ j, a j < b j) →
      Δ*ε^2 ≤ b 0 - a 0 → P ≤ (b 1 - a 1) * (b 2 - a 2) →
    ∀ (s₀ T : ℝ) (N : ℕ) (f : D → Frame.Q (Fin 2) X) (q : List κ → D → ℝ) (S : Set ℝ),
      let J := spacingJet a b L e t f []
      let V := spacingJet a b L e t f [t]
      let m := packedMin a b L e t f
      s₀ < T → 16 ≤ N → m s₀ ≤ (51/50)*i.k*ε^51 →
      (∀ s ∈ Ico s₀ T, ∀ y : Icc a b, 0 < J s y ∧
        ∀ᶠ x in 𝓝 (s • e t + L y.val), ContDiffAt ℝ ∞ f x) →
      (∀ y, J s₀ y ≤ 1 ∧ |V s₀ y + ε*i.k| ≤ K*ε^2) →
      (∀ y : Icc a b, ∀ β : List κ, β.length ≤ 13 →
        ‖samples a b L e t (normalUnits ε ∘ f) β s₀ y‖ ≤ B₀) →
      (∀ u ∈ Ico s₀ T, Time.Clock m s₀ u (clockFactor i*ε) →
        (∀ s ∈ Icc s₀ u, ∀ y, J s y ≤ 1) →
        (∀ s ∈ Icc s₀ u, ∀ y, |V s y - V s₀ y| ≤ 2*ε^5) →
        ∀ s ∈ Icc s₀ u, PaidSlice a b L e t f q N ε E s) →
      T ∈ upperBounds S →
      (T ≤ s₀ + (51/49)*ε^50 → ∀ j > (0:ℝ),
        (∀ s ∈ Ico s₀ T, j ≤ m s) →
        (∀ s ∈ Ico s₀ T, PaidSlice a b L e t f q N ε E s) → ∃ v ∈ S, T < v) →
      (∀ s ∈ Ico s₀ T, Time.Clock m s₀ s (clockFactor i*ε)) ∧
      (∃ G, LastSpacing i ε s₀ T J m G) ∧
      ∀ β : List κ, β.length ≤ 12 → ∃ g : Icc a b → Frame.Q (Fin 2) X,
        Continuous g ∧ TendstoUniformly (samples a b L e t f β) g (𝓝[<] T) ∧
        (∀ s ∈ Ico s₀ T, ∀ y, ‖g y - samples a b L e t f β s y‖ ≤ (B₀+1)*(T-s)) ∧
        ∀ y, ‖g y - samples a b L e t f β s₀ y‖ ≤ ε^5 := by
  let H := (51/50:ℝ)*i.k
  have hH : 0 ≤ H := mul_nonneg (by norm_num) i.k_pos.le
  obtain ⟨r,hr,hr₁,small⟩ := four_clock_margin (fun _ => K)
  filter_upwards [Ioo_mem_nhdsGT hr,
    packed_clock (X := X) A B L e t p hspace hL E H Δ P B₀ K hH hd hp hB i,
    packed_window (X := X) A B L e t p hspace hL E H (clockFactor i) Δ P B₀ hH
      (clockFactor_pos i) hd hp hB] with ε hε clock win
  intro a b sub hab hw harea s₀ T N f q S J V m hT hN cap field hin initial mass hmax restart
  have he := hε.1
  have he₁ := hε.2.le.trans hr₁
  have ha : s₀ ∈ Ico s₀ T := ⟨le_rfl,hT⟩
  have hle : a ≤ b := fun j => (hab j).le
  letI : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hle⟩⟩
  have near (s) (hs : s ∈ Ico s₀ T) (y : Icc a b) := (field s hs y).2
  have hcap : m s₀ ≤ H*ε^50 :=
    cap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he.le he₁ (by decide)) hH)
  have onPrefix (u) (hu : u ∈ Ico s₀ T) :
      Time.Clock m s₀ u (clockFactor i*ε) ∧ IsLeast (range (J u)) (m u) ∧
      (∀ y, |V u y - V s₀ y| ≤ ε^5) ∧
      PaidSlice a b L e t f q N ε E u ∧
      ∀ y : Icc a b, ∀ β : List κ, β.length ≤ 13 →
        ‖samples a b L e t f β u y - samples a b L e t f β s₀ y‖ ≤ ε^5 := by
    have inc : Icc s₀ u ⊆ Ico s₀ T := fun _ h => ⟨h.1,h.2.trans_lt hu.2⟩
    have hf (s) (hs : s ∈ Icc s₀ u) := near s (inc hs)
    obtain ⟨J',V',slab,eq⟩ := packed_slab hle hf
    have h₀ := left_mem_Icc.mpr hu.1
    have h₁ := right_mem_Icc.mpr hu.1
    have least (s) (hs : s ∈ Icc s₀ u) : IsLeast (range (J s)) (m s) := by
      rw [← show J' s = J s from funext fun y => (eq s hs y).1]
      exact slab.least s hs
    have pay (v) (hv : v ∈ Icc s₀ u) (hc : Time.Clock m s₀ v (clockFactor i*ε))
        (upper : ∀ s ∈ Icc s₀ v, ∀ y, J' s y ≤ 1)
        (dr : ∀ s ∈ Icc s₀ v, ∀ y, |V' s y - V' s₀ y| ≤ 2*ε^5) :=
      mass v (inc hv) hc (fun s hs y =>
        (eq s (Icc_subset_Icc_right hv.2 hs) y).1.symm.trans_le (upper s hs y))
        (fun s hs y => by
          have h := dr s hs y
          rw [(eq s (Icc_subset_Icc_right hv.2 hs) y).2,(eq s₀ h₀ y).2] at h
          exact h)
    obtain ⟨hc,upper,dr,_⟩ := clock a b sub hab hw harea s₀ u m N f
      (fun x => (f x).2.1.1) q J' V' hu.1 hN hcap slab
      (fun s hs y => ⟨(eq s hs y).1,(eq s hs y).2,
        ((field s (inc hs) y).1.trans_eq (eq s hs y).1.symm),hf s hs y⟩)
      (fun y => by rw [(eq _ h₀ y).1,(eq _ h₀ y).2]; exact hin y)
      initial pay
    have full := pay u h₁ hc upper (fun s hs y =>
      (dr s hs y).trans (by linarith only [pow_pos he 5]))
    refine ⟨hc,least u h₁,fun y => ?_,full u h₁,?_⟩
    · have h := dr u h₁ y
      rw [(eq _ h₁ y).2,(eq _ h₀ y).2] at h
      exact h
    · have hnow := win a b sub hab hw harea s₀ u _ m N f (fun x => (f x).2.1.1) q
        he₁ le_rfl hN hcap hc (fun s hs y =>
          ⟨(least s hs).2 ⟨y,rfl⟩,(eq s hs y).1.symm.trans_le (upper s hs y)⟩)
        hf full initial u h₁
      exact fun y β hb => ((hnow y β).1 hb).1
  have trace := trace_of_drift hT he he₁ near initial (fun s hs => (onPrefix s hs).2.2.2.2)
  refine ⟨fun s hs => (onPrefix s hs).1,?_,trace⟩
  obtain ⟨g,cg,lg,_⟩ := trace [] (by simp)
  let proj := (ContinuousLinearMap.fst ℝ ℝ (Fin 2 → ℝ)).comp (Frame.G (Fin 2) X)
  refine ⟨proj ∘ g,last_of_rates (V := V) hT he (proj.continuous.comp cg)
    (proj.uniformContinuous.comp_tendstoUniformly lg) (fun s hs y => (field s hs y).1)
    (fun s hs => (onPrefix s hs).2.1) cap ?_ (fun y => (hin y).2)
    (small ε he hε.2.le i) (fun s hs => (onPrefix s hs).2.2.1) hmax
    (fun h j hj floor => restart h j hj floor (fun s hs => (onPrefix s hs).2.2.2.1))⟩
  intro s hs y
  obtain ⟨g',hg',eq⟩ := smooth_on_slice (a := a) (b := b) (L := L) (v := s • e t) (near s hs)
  exact spacingJet_deriv ⟨g',hg',eq y⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
