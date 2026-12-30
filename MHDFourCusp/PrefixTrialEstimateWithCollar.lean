import MHDFourCusp.PrefixIncreaseCollar
import MHDFourCusp.HighTraceSpatial
import MHDFourCusp.HighTrialCell
import MHDFourCusp.HighNearJets

/-! The energy improvement on the physical trial strip. The only
remaining propagation input is the ordinary exterior collar bound;
all coefficients and the cutoff multiplier are chosen before its
endpoint. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box)
open MHD.CartesianEnergy (bottom top)
open Hierarchy (augmented direct EndSigns)

theorem fixed_trial_increase {i : Family} {κ H R D D₂ A J O C δ W F K L C₀ G m j H₀ : ℝ}
    {N n₀ : ℕ} (hr : LowRadius i κ H) (o : FixedOrder i κ R J O n₀)
    (mc : MassControl i κ (R+1) C)
    (hd : 0 < δ) (hW : 0 < W) (hD : 0 ≤ D) (hD₂ : 0 < D₂) (hH : 0 < H₀)
    (hn : n₀ ≤ N) (hG : 0 < G) (hm : 0 < m) (hj : 0 < j) (hK : 0 ≤ K) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {b : Box} {f : PressureRows.Chart} {v : ℝ → ℝ},
        b.lo = bottom δ → b.hi = top δ → b.χ = cutoff δ →
        f.e = branch i ε →
        Top.Tube b f v rest κ R D (fraction i*ε) → Second b f D₂ →
        PressureTrace i b f ε R A →
        InitialSigns b f G m → Near b f ε →
        b.On (fun x => SmallCoefficient.Low f x ε (J+1)) →
        Top.Envelope f.e rest κ H₀ →
        b.On (fun x => ∀ α : Word, α.length ≤ 13 → ‖(jet α (state f) x).2.2‖ ≤ (C₀+3)*ε^2) →
        (∀ t ∈ Icc b.start b.stop, Sobolev.Low b f L t) →
        (∀ t ∈ Icc b.start b.stop, ε^2 * direct b f N t ≤ K) →
        SmallDensity.direct ε b f N b.start ≤ W →
        Closing.Collar b f N j F →
        Increase b f N W := by
  let A₀ := (51/50:ℝ)*i.k
  have hA₀ : 0 < A₀ := mul_pos (by norm_num) i.k_pos
  let G₀ := max 1 (A₀ ^ (1/10:ℝ))
  obtain ⟨Cₛ,hCₛ,Y,hY,hemb⟩ := trace_factor δ hd F K
  let S := max 1 (max (C₀+3) (max L (Y*G₀)))
  have hS : 1 ≤ S := le_max_left _ _
  obtain ⟨p⟩ := choose_increase_plan (R := R) (D₂ := D₂) (A := A) (G := 2*G) (G₀ := G₀) (N := N) hr hD hS
  obtain ⟨region,dom,_⟩ := hr.toRadius.region (zero_lt_one : 0 < (1:ℝ)) (R+1)
  have eq : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  rw [eq] at region
  obtain ⟨P,hP,range⟩ := Hierarchy.collar_uniform_units region.compact p.k.constants.test.regular
    (fun z hz => (Top.form_smooth (dom z hz)).of_le (by simp)) hj
  let b₀ := ClockVariation.box 1 1 hd
  let K_e := Hierarchy.collarPrice b₀ N P F
  let V := Hierarchy.vol b₀ b₀.start + C*W
  have hK_e : 0 ≤ K_e := Hierarchy.collarPrice_nonneg hP b₀ N F
  have margin (z : ℝ) (hz : 0 < z) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2*ε^5 ≤ z := by
    have h : ContinuousAt (fun ε : ℝ => 2*ε^5) 0 := by fun_prop
    exact (eventually_nhdsWithin_of_eventually_nhds
      (h.eventually_lt continuousAt_const (by simpa using hz))).mono fun _ h => h.le
  filter_upwards [p.with_collar (V := V) (A₀ := A₀) (K_e := K_e) (C₀ := C₀)
    (F := F) (K := K) (L := L) (Oₛ := Cₛ) o mc hW hD hH hn (le_max_left _ _) hS
    ((le_max_left _ _).trans (le_max_right _ _)) hK_e hK hCₛ hP range
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (le_max_right _ _),
    p.k.regular hr hD₂ (fraction i), Ioc_mem_nhdsGT zero_lt_one, margin G hG, margin m hm]
    with ε hmain hplan he hGε hmε
  intro b f v hl hh hχ eq' tube second trace signs near low env res lowjet raw hinit collar
  have dur : b.stop-b.start ≤ 2*ε^50 := (trace.duration tube he.1).le.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg he.1.le 50))
  obtain ⟨ψ,hψ,prep⟩ := hplan
  have ready := prep b f v eq' tube second dur trace.toNormalFace trace.floor
  have ends := signs.near hG tube.toStrip near hmε hGε
  obtain ⟨z,hz,hz'⟩ := trace.low
  have scale : ShortStrip.Scale (Top.μ b f) b.start (fraction i*ε) A₀ (fraction i) ε :=
    ⟨he.1,hA₀.le,fraction_pos i,((ready.tube.toStrip.lower (left_mem_Icc.mpr b.time) hz).trans hz'),le_rfl⟩
  obtain ⟨emb,hfactor⟩ := hemb hl hh
  have sf : Sobolev.factor b Cₛ F K * G₀ ≤ S :=
    (mul_le_mul_of_nonneg_right hfactor (zero_le_one.trans (le_max_left _ _))).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hkn : b.On (fun x => LowerMatrix.normalized ε (state f x) ∈ rangeSet κ (R+1)) :=
    fun t ht z hz => (ready.normalized t ht z hz).2.1
  have start := (mc.compare he.1 he.2 eq' ready.tube ready.bounds hkn N b.start
    (left_mem_Icc.mpr b.time)).forward.trans
      (mul_le_mul_of_nonneg_left hinit (zero_le_one.trans mc.one))
  have hvol : Hierarchy.vol b b.start = Hierarchy.vol b₀ b₀.start :=
    trace_mass hl hh hχ b.start b₀.start
  have initial : augmented b f ψ (p.k.ν₀/ε) N b.start ≤ V := by
    unfold augmented V
    rw [hvol]
    exact add_le_add_left start _
  have hedge : Hierarchy.collarPrice b N P F ≤ K_e := by
    unfold K_e Hierarchy.collarPrice Hierarchy.oneCollar Hierarchy.cutVariation
    rw [hl,hh]
    have hsl : b.slope = b₀.slope := by
      funext z
      unfold Box.slope
      rw [hχ]
      rfl
    rw [hsl]
    exact le_rfl
  exact hmain ready eq' low env ends emb collar raw lowjet sf res scale dur hψ.smooth initial hedge

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.fixed_trial_increase
