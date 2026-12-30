import MHDFourCusp.GeneralEntranceFloor

/-!
# The first spacing minimum at physical accuracy on every subcell
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryAccuracy) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen Chart)
open PressureEnergy (Box Space)
open PressureWord.Top (μ Cell level)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
variable {δ C ε : ℝ}

theorem lower_price (c : PlaneBounds) (i : Family) (hB : 0 < B) (hJ : 1 < J)
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hn : 3 ≤ n) :
    ∃ D ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      s.t-s.u ≤ ε → ε*i.k*(s.t-s.u) - D*ε^2*(s.t-s.u) ≤ s.thickness s.target := by
  have slipBound := slip_words (c := c) (i := i) (B := B) hk hN hn hJ hk
  obtain ⟨A,hA,ha⟩ := physical_scale (f := slip) (fun s => pow_pos s.pos 2) slipBound
  obtain ⟨C,hC,hc⟩ := uniform_rate c i hB hJ hk hN hn
  have hj := zero_lt_one.trans hJ
  refine ⟨4*J*B+A+C,by positivity,?_⟩
  filter_upwards [hc] with ε rate
  rintro s rfl hs
  have price : |step normalIndex s.slip s.target| ≤ A*s.ε^2 := by
    rw [← Real.norm_eq_abs]; exact ha s [normalIndex] le_rfl
  have hi := mul_le_mul_of_nonneg_right (abs_le.mp (rate s rfl)).2 s.remaining.le
  linarith only [hi,s.intercept_lower hk hn hJ hs price]

structure AccurateFace (i : Family) (b : Box) (f : Chart) (ε C : ℝ) : Prop where
  lower : ∀ z ∈ Icc b.lo b.hi, i.k*ε^51 - C*ε^52 ≤ f.J (PressureEnergy.event b.start z)
  axis : ∀ z ∈ Icc b.lo b.hi, z 0 = 0 → f.J (PressureEnergy.event b.start z) ≤ i.k*ε^51 + C*ε^52

theorem accurate_face (c : PlaneBounds) (i : Family) (hB : 0 < B) (hJ : 1 < J)
    (hk : 2 ≤ k) (hN : 1 ≤ N) (hn : 3 ≤ n) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      ∀ (e : Eigen) {δ : ℝ} (hd : 0 < δ), δ < s.ρ/2 →
        AccurateFace i (s.face hd) (s.chart e) ε C := by
  obtain ⟨A,hA,low⟩ := lower_price c i hB hJ hk hN hn
  obtain ⟨D,_,mid⟩ := central_price c i hB hJ hk hN hn
  refine ⟨max A D,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [low,mid] with ε la ma
  rintro s rfl e δ hd hr
  have cut (z) (hz : z ∈ Icc (s.face hd).lo (s.face hd).hi) :
      s.t - (s.onFace hd hr z hz).u = s.ε^50 := sub_sub_cancel _ _
  constructor
  · intro z hz
    rw [s.face_target hd hr z hz]
    let p := s.onFace hd hr z hz
    refine le_trans ?_ (la p rfl s.face_short)
    change _ ≤ s.ε*i.k*(s.t-p.u)-A*s.ε^2*(s.t-p.u)
    rw [cut z hz,show s.ε*i.k*s.ε^50 = i.k*s.ε^51 by ring,
      show A*s.ε^2*s.ε^50 = A*s.ε^52 by ring]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos s.pos _).le) _
  · intro z hz h
    rw [s.face_target hd hr z hz]
    let p := s.onFace hd hr z hz
    have b := (abs_le.mp (ma p rfl h s.face_short)).2
    have eq : p.t-p.u = s.ε^50 := cut z hz
    rw [eq,show s.ε*i.k*s.ε^50 = i.k*s.ε^51 by ring,
      show D*s.ε^2*s.ε^50 = D*s.ε^52 by ring] at b
    exact sub_le_iff_le_add'.mp (b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_pos s.pos 52).le))

theorem AccurateFace.transfer {b : Box} {q f : Chart} (h : AccurateFace i b f ε C)
    (hm : MatchesFace b f b q) : AccurateFace i b q ε C := by
  have eq (y) (hy : y ∈ Icc b.lo b.hi) :
      q.J (PressureEnergy.event b.start y) = f.J (PressureEnergy.event b.start y) :=
    congrArg (fun v : PressureWord.Q => v.2.1.1) (hm.state_germ y hy).eq_of_nhds
  exact ⟨fun z hz => (h.lower z hz).trans_eq (eq z hz).symm,
    fun z hz h₀ => (eq z hz).trans_le (h.axis z hz h₀)⟩

theorem AccurateFace.minimum {b : Box} {q : Chart} (h : AccurateFace i b q ε C)
    (t : Box) (sub : Icc t.lo t.hi ⊆ Icc b.lo b.hi) (hz : (0:Space) ∈ Icc t.lo t.hi) :
    |μ t q b.start - i.k*ε^51| ≤ C*ε^52 := by
  have low : i.k*ε^51 - C*ε^52 ∈ lowerBounds (range (level t q b.start)) := by
    rintro _ ⟨z,rfl⟩
    exact h.lower z (sub z.property)
  have atZero := mem_range_self (f := level t q b.start) ⟨0,hz⟩
  have a : i.k*ε^51 - C*ε^52 ≤ μ t q b.start := le_csInf ⟨_,atZero⟩ low
  have d : μ t q b.start ≤ i.k*ε^51 + C*ε^52 :=
    (csInf_le ⟨_,low⟩ atZero).trans (h.axis 0 (sub hz) rfl)
  exact abs_le.mpr ⟨by linarith only [a],by linarith only [d]⟩

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.lower_price
#print axioms MHDFourCusp.MHD.General.Entry.Sample.accurate_face
#print axioms MHDFourCusp.MHD.General.Entry.Sample.AccurateFace.transfer
#print axioms MHDFourCusp.MHD.General.Entry.Sample.AccurateFace.minimum
