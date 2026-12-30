import MHDFourCusp.FirstWindow

/-!
# Local extension criterion for one point of the first horizontal face

The word bound H may depend arbitrarily on the datum, the point and ε.
Only the state radius must be uniform at the amplitude scale. Neither
a trace at the point nor existence there is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 9200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
open Cusp PressureEnergy Set Filter Topology Regional
open PressureWord.Top.Joint
open PressureWord.Top.Joint.Fiber (atLabel)
open FullBoundary (Development Greatest)
open scoped ContDiff

variable {s H B ε d : ℝ} {p : Point} {L : ℕ}

theorem slice_room (hd : 0 < d) {y : Space}
    (time : |s-clock p| < d) (space : ‖y-Cartesian.spaceProj 2 p‖ < d) :
    dist (atLabel s y) p < d := by
  rw [dist_eq_norm,pi_norm_lt_iff hd]
  intro j
  cases j with
  | none =>
    change ‖clock (atLabel s y)-clock p‖ < d
    rw [show clock (atLabel s y) = s from Collar.instant _ _,Real.norm_eq_abs]
    exact time
  | some i =>
    have hy := (norm_le_pi_norm (y-Cartesian.spaceProj 2 p) i).trans_lt space
    change ‖(Cartesian.spaceProj 2 (atLabel s y)-Cartesian.spaceProj 2 p) i‖ < d
    rwa [Collar.projected]

theorem small_disk_order (m : ℕ) (hH : 0 ≤ H) (hB : 0 < B) (he : 0 < ε) (hd : 0 < d) :
    ∃ L : ℕ, 0 < (L:ℝ) ∧ 2*(L:ℝ)⁻¹ < d ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ m → ((L:ℝ)⁻¹)^n * (3^n*H) ≤ B*ε := by
  let r := min 1 (min (d/3) (B*ε/(3^m*H+1)))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨L,hL,_,hi⟩ := Collar.inverse_radius (show r ∈ Ioc (0:ℝ) 1 from ⟨hr,min_le_left _ _⟩)
  obtain ⟨small,width⟩ := le_min_iff.mp hi
  obtain ⟨room,price⟩ := le_min_iff.mp width
  refine ⟨L,hL,by linarith only [room,hd],?_⟩
  intro n hn hm
  have a := pow_le_of_le_one (inv_pos.mpr hL).le small (by omega : n ≠ 0)
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hm) hH
  exact (mul_le_mul a (b.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    (inv_pos.mpr hL).le).trans ((le_div_iff₀ (by positivity)).mp price)

theorem small_disk (hH : 0 ≤ H) (hB : 0 < B) (he : 0 < ε) (hd : 0 < d) :
    ∃ L : ℕ, 0 < (L:ℝ) ∧ 2*(L:ℝ)⁻¹ < d ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 6 → ((L:ℝ)⁻¹)^n * (3^n*H) ≤ B*ε :=
  small_disk_order 6 hH hB he hd

theorem restart_regular (hB : 0 < B) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ H ≥ (0:ℝ), ∀ {ξ : Space → State}
      (u : Development (perturbedProblem ε ξ)), Greatest u →
      ∀ p, 0 < clock p →
        (∀ᶠ z in 𝓝 p, clock z < clock p →
          z ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol z ∧ ‖u.sol z-rest‖ ≤ B*ε ∧
            ∀ α : PressureWord.Word, α.length ≤ 6 → ‖PressureWord.jet α u.sol z‖ ≤ H) →
        p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p := by
  obtain ⟨η,ball⟩ := exists_ball
  have safe : Metric.ball rest η ⊆ Ω :=
    fun _ hv => (ball.oblique (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hv).le)).1
  obtain ⟨ρ,hρ,A,_,solve⟩ := Collar.independent_patch hB.le ball.pos safe 0
  filter_upwards [solve,self_mem_nhdsWithin] with ε patch he H hH ξ u hu p hp live
  change 0 < ε at he
  obtain ⟨d,hd,near⟩ := Metric.mem_nhds_iff.mp live
  obtain ⟨L,hL,room,fee⟩ := small_disk hH hB he hd
  let σ := (L:ℝ)⁻¹
  have hσ : 0 < σ := inv_pos.mpr hL
  let a := min (clock p) (min (ρ*σ/2) (σ/16))
  have ha : 0 < a := by unfold a; positivity
  let s := clock p-a/2
  have bounds := lt_min_iff.mp (show a/2 < min (clock p) (min (ρ*σ/2) (σ/16))
    from half_lt_self ha)
  have hs : 0 < s := sub_pos.mpr bounds.1
  have short : s < clock p := sub_lt_self _ (half_pos ha)
  let x := Cartesian.spaceProj 2 p
  have bottom (y : Space) (hy : ‖y-x‖ ≤ 2*σ) :
      atLabel s y ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol (atLabel s y) ∧
      ‖u.sol (atLabel s y)-rest‖ ≤ B*ε ∧
      ∀ α : PressureWord.Word, α.length ≤ 6 → ‖PressureWord.jet α u.sol (atLabel s y)‖ ≤ H := by
    have time : |s-clock p| < d := by
      rw [abs_sub_comm,abs_of_pos (sub_pos.mpr short),show clock p-s=a/2 by dsimp [s]; ring]
      change 2*σ < d at room
      linarith only [(lt_min_iff.mp bounds.2).2,room,hσ]
    have z := slice_room hd time (hy.trans_lt room)
    exact near (Metric.mem_ball.mpr z) ((show clock (atLabel s y) = s from Collar.instant _ _).trans_lt short)
  have ready : Collar.Ready (0+6) B ε L x (Collar.slab u.sol s) := by
    apply Collar.ready_scaled he hL
    intro y hy
    obtain ⟨_,sm,state,letters⟩ := bottom y hy
    refine ⟨sm.comp y (f := atLabel s) (contDiffAt_const.add (Cartesian.spatial 2).contDiff.contDiffAt),
      state,?_⟩
    intro n hn h₆
    have word : ∀ β : Word n, ‖spaceJet β u.sol (atLabel s y)‖ ≤ H :=
      fun β => letters _ (by simp only [List.length_map,List.length_ofFn]; exact h₆)
    exact (mul_le_mul_of_nonneg_left (spatial_norm sm hH word) (by positivity)).trans (fee n hn h₆)
  have base : Collar.Base u u.sol s σ x := by
    intro z ht hx
    have e : atLabel s (Cartesian.spaceProj 2 z) = z := ht ▸ Collar.reconstruct z
    obtain ⟨inside,sm,_⟩ := bottom (Cartesian.spaceProj 2 z) (by linarith only [hx,hσ])
    rw [e] at inside sm
    have pos : 0 < clock z := hs.trans_eq ht.symm
    exact ⟨inside,sm,MaterialPath.solves_near u (Subset.refl Ω) inside pos⟩
  obtain ⟨v,q⟩ := patch L s x _ hL ready
  have h := q.attach (ball.actual hu) hs hσ (mul_pos hρ hσ) base bounds.2 p short.le
    (show clock p-s ≤ a/2 by dsimp [s]; linarith) (by unfold x; rw [sub_self,norm_zero]; positivity)
  exact ⟨h.1,h.2.1⟩

end MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.restart_regular
