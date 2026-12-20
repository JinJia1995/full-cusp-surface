import EulerDomain
import EulerGraph
import EulerWave

/-!
# Plane acoustic data and the hypotheses of the cusp theorem

The scalar function w prescribes the speed along a simple wave.
Assume that its derivative has compact support and a strict negative
minimum with positive second derivative there. Positivity of the
sound variable along the wave is the only state restriction.
-/
namespace Cusp.Euler
open Cartesian Set Filter
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {κ s : ℝ}

variable {w : ℝ → ℝ} {x₀ : ℝ}

theorem profile_stationary (κ s : ℝ) (U : State n) (hw : Differentiable ℝ w)
    (tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0) :
    ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) →
      profile κ s U w x = profile κ s U w y := by
  obtain ⟨r,hd⟩ := tail
  refine ⟨r+1,?_⟩
  intro x y pair
  have eq : w x = w y := by
    rcases pair with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · apply isOpen_Ioi.is_const_of_deriv_eq_zero (s := Ioi r) isPreconnected_Ioi
        hw.differentiableOn _ (show r < x by linarith) (show r < y by linarith)
      exact fun z hz => hd z ((le_of_lt hz).trans (le_abs_self z))
    · apply isOpen_Iio.is_const_of_deriv_eq_zero (s := Iio (-r)) isPreconnected_Iio
        hw.differentiableOn _ (show x < -r by linarith) (show y < -r by linarith)
      intro z hz
      have h : z < -r := hz
      exact hd z (by linarith only [h,neg_le_abs z])
  simp only [profile,eq]

theorem datum (hk : 0 < κ) (hs : s^2 = 1) (U : State n)
    (hw : ContDiff ℝ ∞ w) (comp : Plane.Compression w x₀)
    (positive : ∀ x, 0 < profile κ s U w x none) :
    SimpleWave.Datum (symbols n κ s) (C κ 0) (profile κ s U w) w x₀ := by
  refine ⟨profile_smooth κ s U hw,hw,fun x => profile_wave hk hs U hw x (positive x),
    comp,Eventually.of_forall (fun x => (profile_speed hk hs U w x).symm),
    Eventually.of_forall ?_,Eventually.of_forall (fun x => normalized hs κ (profile κ s U w x,0)),
    (speed_smooth n κ s).differentiable (by simp) _,oriented hk hs _⟩
  intro x v hv
  apply simple hk hs (profile κ s U w x,0) (positive x) v
  rw [matrix_plane,profile_speed hk hs,hv,sub_self]

theorem region (hk : 0 < κ) (hs : s^2 = 1)
    (K : Set (Frame.Q (Fin n) (State n))) (compact : IsCompact K)
    (positive : Prod.fst '' K ⊆ states n) :
    NormalRows.Region (symbols n κ s) K univ := by
  refine ⟨compact,isOpen_univ,subset_univ _,fun z _ => regular κ s z,?_⟩
  intro z hz
  let p := Normal.Symbols.uk z
  have hp : 0 < p.1 none := positive ⟨z,hz,rfl⟩
  exact ⟨bilinear n,normalized hs κ p,B_symm,B_pos,matrix_adj κ s p,kernel_eq hk hs p hp⟩

theorem problem (hn : 2 ≤ n+1) (hk : 0 < κ) (hs : s^2 = 1) (U : State n)
    (hw : ContDiff ℝ ∞ w) (comp : Plane.Compression w x₀)
    (tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0)
    (positive : ∀ x, 0 < profile κ s U w x none) :
    ∃ K : Set (Frame.Q (Fin n) (State n)),
      Nonempty (Problem (symbols n κ s) (fun _ => B n) (C κ 0) K univ
        (profile κ s U w) w x₀ (states n)) := by
  obtain ⟨K,compact,convex,room,sub⟩ := graph_ball (profile κ s U w x₀) (positive x₀)
  exact ⟨K,⟨{
    wave := datum hk hs U hw comp positive
    tail := tail
    stationary := profile_stationary κ s U comp.d₁ tail
    laws := laws κ s K
    hs := fun _ _ => contDiffAt_const
    pos := fun _ _ => B_pos
    symm := fun _ _ => B_symm
    hd := hn
    p := region hk hs K compact sub
    hv := convex
    hadj := fun z _ => matrix_adj κ s (Normal.Symbols.uk z)
    room := room
    ho := states_open n
    proj := sub
    inside := fun x _ hr => state_segment (u := profile κ s U w x₀) (v := profile κ s U w x)
      (positive x₀) (positive x) hr
    B₀ := fun _ => B n
    hB₀ := fun _ _ => contDiffAt_const
    pos₀ := fun _ _ => B_pos
    sym₀ := fun _ _ => B_symm
    hA := fun _ _ => (C_smooth κ 0).contDiffAt
    hD := fun i _ _ => (C_smooth κ i.succ).contDiffAt
    adjA := fun z _ => C_adj κ 0 z
    adjD := fun i z _ => C_adj κ i.succ z
  }⟩⟩

end
end Cusp.Euler
