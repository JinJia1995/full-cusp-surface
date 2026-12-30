import MHDFourCusp.OrderScalarPair
import MHDFourCusp.OrderOpenProfile

/-!
# The C³ openness assertion for pressure and velocity separately
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

variable {P V F G : ℝ → ℝ} {a τ : Family → ℝ} {η δ : ℝ}

theorem pair_iterated (hp : ContDiff ℝ ∞ P) (hv : ContDiff ℝ ∞ V) (n : ℕ) :
    iteratedDeriv n (pair P V) = pair (iteratedDeriv n P) (iteratedDeriv n V) := by
  induction n with
  | zero => rw [iteratedDeriv_zero,iteratedDeriv_zero,iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ,iteratedDeriv_succ]
    have hh {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :=
      (contDiff_infty.mp h (n+1)).differentiable_iteratedDeriv n
        (by exact_mod_cast Nat.lt_succ_self n)
    have e (f g : ℝ → ℝ) : pair f g =
        fun x => f x • acoustic 1 0 + g x • acoustic 0 1 :=
      funext fun _ => acoustic_split _ _
    rw [e,e]
    exact funext fun x =>
      ((((hh hp x).hasDerivAt.smul_const _).add ((hh hv x).hasDerivAt.smul_const _)).deriv)

theorem pair_control (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ p v q w : ℝ, dist q p < δ → dist w v < δ →
      dist (acoustic q w) (acoustic p v) < η := by
  have hc : Continuous fun z : ℝ × ℝ => acoustic z.1 z.2 := by
    rw [show (fun z : ℝ × ℝ => acoustic z.1 z.2) =
      fun z => z.1 • acoustic 1 0 + z.2 • acoustic 0 1 from
        funext fun _ => acoustic_split _ _]
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  obtain ⟨δ,hδ,ok⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0,0))) η hη
  refine ⟨δ,hδ,?_⟩
  intro p v q w hp hv
  have h : dist (q-p,w-v) ((0:ℝ),0) < δ := by
    simpa only [Prod.dist_eq,dist_zero_right,← dist_eq_norm] using max_lt hp hv
  have e := ok h
  change dist (acoustic (q-p) (w-v)) (acoustic 0 0) < η at e
  rw [acoustic_zero,dist_zero_right] at e
  have eq : acoustic (q-p) (w-v) = acoustic q w - acoustic p v := by
    rw [acoustic_split,acoustic_split q,acoustic_split p,sub_smul,sub_smul]
    abel
  rwa [dist_eq_norm,← eq]

theorem scalar_open (hp : ContDiff ℝ ∞ P) (hv : ContDiff ℝ ∞ V)
    (h : InitialTest (background 1) (pair P V) a τ)
    (inj : Function.Injective τ) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ F G, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      HasCompactSupport F → HasCompactSupport G → NearThree δ P F → NearThree δ V G →
      ∃ b σ, InitialTest (background 1) (pair F G) b σ ∧
        dist b a < η ∧ dist σ τ < η ∧ (∀ i j, σ i < σ j ↔ τ i < τ j) := by
  obtain ⟨e,he,stable⟩ := profile_open h inj hη
  obtain ⟨δ,hδ,ok⟩ := pair_control he
  refine ⟨δ,hδ,?_⟩
  intro F G hf hg sf sg closeF closeG
  apply stable _ (pair_plane hf hg sf sg)
  intro n hn x
  rw [pair_iterated hf hg,pair_iterated hp hv]
  exact ok _ _ _ _ (closeF n hn x) (closeG n hn x)

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.pair_iterated
#print axioms MHDFourCusp.MHD.General.Prescribed.pair_control
#print axioms MHDFourCusp.MHD.General.Prescribed.scalar_open
