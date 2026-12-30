import MHDFourCusp.MixedTheorem
import MHDFourCusp.PhysicalEstimate

/-!
# Spatial wave derivatives for regular restart

Fix a positive lower bound m for the principal spacing at the point under
consideration. We first estimate the reciprocal in the label variable.
The identity ∂ₓ = J⁻¹∂ₐ can then be iterated, with each application
using exactly one further label derivative. The constants may depend on m.
No lower bound away from the evaluation point is needed.
-/

set_option autoImplicit false
namespace MHDFourCusp.Physical
open Set Filter Topology Mixed MHD MHD.PlaneEquations
open Interaction (graph spacing)
open Wall (mhd spatial)
open PlaneRays (Background X α)
open PlaneFlow (Below)
open scoped ContDiff
noncomputable section

section Reciprocal
variable {S : Type} [Sample S] {f : Obs S} {n : ℕ} {m : ℝ}

theorem reciprocal (h : Box n 0 (fun _ => 1) f)
    (hm : 0 < m) (hmin : ∀ s, m ≤ f s (pt s)) :
    Box n 0 (fun _ => 1) (fun s z => (f s z)⁻¹) := by
  have pos (s : S) := hm.trans_le (hmin s)
  have live (s : S) : ∀ᶠ z in 𝓝 (pt s), 0 < f s z :=
    (h.reg s).here.continuousAt (lt_mem_nhds (pos s))
  have reg (s : S) : Local (fun z => (f s z)⁻¹) (pt s) :=
    Filter.Eventually.mono (Filter.Eventually.and (h.reg s) (live s))
      fun _ hz => hz.1.inv hz.2.ne'
  have base : Box 0 0 (fun _ => 1) (fun s z => (f s z)⁻¹) := by
    refine Box.of_bound reg (fun _ => zero_le_one) (inv_pos.mpr hm).le ?_
    intro s k hk j hj
    rw [Nat.eq_zero_of_le_zero hk,Nat.eq_zero_of_le_zero hj,mul_one]
    change |(f s (pt s))⁻¹| ≤ _
    rw [abs_of_pos (inv_pos.mpr (pos s)),inv_le_inv₀ (pos s) hm]
    exact hmin s
  clear reg
  induction n with
  | zero => exact base
  | succ n ih =>
    have hu := ih (h.restrict (Nat.le_succ _) le_rfl)
    refine base.raise (((hu.left hu).left h.drop).neg.congr ?_)
    intro s
    filter_upwards [show ∀ᶠ z in 𝓝 (pt s), Commuted.Smooth (f s) z from h.reg s,
      live s] with z hz hp
    have hd := (hasDerivAt_inv hp.ne').comp_hasFDerivAt z
      (hz.differentiableAt (by simp)).hasFDerivAt
    unfold Commuted.L Commuted.D
    rw [show (fun x => (f s x)⁻¹) = (fun y : ℝ => y⁻¹) ∘ f s from rfl,hd.fderiv]
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,inv_pow]
    ring

end Reciprocal

/-- A sample in a single characteristic strip, with arbitrary amplitude,
family, and expansion order. -/
structure Strip (N : ℕ) (B m : ℝ) where
  i : Family
  U : Field
  X : Scalar
  q : Point
  ε : ℝ
  p : ℕ
  pos : 0 ≤ ε
  small : ε ≤ 1
  smooth : Local X q
  regular : Wall.Regular mhd U (graph X q)
  lower : m ≤ spacing X q
  estimates : Bounds i U X q N p B ε

variable {N : ℕ} {B m : ℝ}

namespace Strip

instance : Sample (Strip N B m) where pt s := s.q

def pull (j : Family) (k : ℕ) (s : Strip N B m) :=
  spatial mhd j k s.U ∘ graph s.X

def J (s : Strip N B m) := spacing s.X

variable (s : Strip N B m)

theorem near : ∀ᶠ q in 𝓝 s.q,
    ContDiffAt ℝ ∞ s.X q ∧ Wall.Regular mhd s.U (graph s.X q) :=
  Filter.Eventually.and s.smooth
    ((Interaction.graph_hasFDerivAt
      (s.smooth.here.differentiableAt (by simp))).continuousAt.tendsto.eventually s.regular.near)

theorem pull_smooth (j : Family) (k : ℕ) : Local (pull j k s) s.q :=
  s.near.mono fun q h => (Wall.smooth_spatial mhd j k h.2).comp q (contDiffAt_fst.prodMk h.1)

theorem change (hm : 0 < m) (j : Family) (k : ℕ) :
    (fun q => (s.J q)⁻¹ * Commuted.L (pull j k s) q) =ᶠ[𝓝 s.q] pull j (k+1) s := by
  have hp : ∀ᶠ q in 𝓝 s.q, 0 < s.J q :=
    (s.smooth.deriv (0,1)).here.continuousAt (lt_mem_nhds (hm.trans_le s.lower))
  filter_upwards [s.near,hp] with q hq hpos
  have hd := (Interaction.graph_derivatives (hq.1.differentiableAt (by simp))
    ((Wall.smooth_spatial mhd j k hq.2).differentiableAt (by simp))).2
  rw [smul_eq_mul] at hd
  unfold pull Commuted.L Commuted.D
  unfold J at hpos ⊢
  rw [hd,inv_mul_cancel_left₀ hpos.ne']
  rfl

theorem bound (hB : 0 ≤ B) (r : Mixed.Row) (k : ℕ) (hk : k ≤ N) :
    |label k (Mixed.Row.obs s.i s.U s.X r) s.q| ≤ B := by
  have hε := s.pos
  have hs := s.small
  have hr : Mixed.Row.scale s.p s.ε r ≤ 1 := by
    cases r <;> simp only [Mixed.Row.scale] <;> first | exact hs | exact le_rfl |
      exact pow_le_one₀ hε hs
  exact (s.estimates r k 0 hk).trans (mul_le_of_le_one_right hB hr)

theorem box_J (hB : 0 ≤ B) : Box N 0 (fun _ : Strip N B m => 1) J := by
  refine Box.of_bound (fun s => s.smooth.deriv _) (fun _ => zero_le_one) hB ?_
  intro s k hk j hj
  rw [Nat.eq_zero_of_le_zero hj,mul_one]
  exact s.bound hB .spacing k hk

theorem box_v (hB : 0 ≤ B) :
    Box N 0 (fun _ : Strip N B m => 1) (fun s => amplitude s.i s.U s.X) := by
  refine Box.of_bound ?_ (fun _ => zero_le_one) hB ?_
  · intro s
    exact s.near.mono fun q hq => (Commuted.D_smooth (0,1) hq.1).mul
      ((Wall.smooth_w mhd s.i hq.2).comp q (contDiffAt_fst.prodMk hq.1))
  · intro s k hk j hj
    rw [Nat.eq_zero_of_le_zero hj,mul_one]
    exact s.bound hB .amplitude k hk

theorem box_weak (hB : 0 ≤ B) (j : Family) :
    Box N 0 (fun _ : Strip N B m => 1) (fun s => weak s.i s.U s.X j) := by
  refine Box.of_bound ?_ (fun _ => zero_le_one) hB ?_
  · intro s
    by_cases he : j = s.i
    · rw [he,weak_self]
      exact Filter.Eventually.of_forall fun _ => contDiffAt_const
    · rw [weak_eq he]
      exact s.pull_smooth j 0
  · intro s k hk l hl
    rw [Nat.eq_zero_of_le_zero hl,mul_one]
    exact s.bound hB (.weak j) k hk

theorem box_inv (hB : 0 ≤ B) (hm : 0 < m) :
    Box N 0 (fun _ : Strip N B m => 1) (fun s q => (s.J q)⁻¹) :=
  reciprocal (box_J hB) hm Strip.lower

theorem box_pull_zero (hB : 0 ≤ B) (hm : 0 < m) (j : Family) :
    Box N 0 (fun _ : Strip N B m => 1) (pull j 0) := by
  obtain ⟨C,hc,h₁⟩ := ((box_inv (N := N) hB hm).left (box_v hB)).bound
  obtain ⟨D,hd,h₂⟩ := (box_weak (N := N) (m := m) hB j).bound
  refine Box.of_bound (fun s => s.pull_smooth _ _) (fun _ => zero_le_one) (add_nonneg hc hd) ?_
  intro s k hk n hn
  by_cases he : j = s.i
  · have hh : pull j 0 s =ᶠ[𝓝 (pt s)]
        (fun q => (s.J q)⁻¹ * amplitude s.i s.U s.X q) := by
      have hp : ∀ᶠ q in 𝓝 (pt s), 0 < spacing s.X q :=
        (s.smooth.deriv (0,1)).here.continuousAt (lt_mem_nhds (hm.trans_le s.lower))
      filter_upwards [hp] with q hq
      rw [he,amplitude,J,inv_mul_cancel_left₀ hq.ne']
      rfl
    rw [part,Commuted.T_congr n (label_congr k hh)]
    exact ((h₁ s k hk).bound n hn).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hd) zero_le_one)
  · have hh : pull j 0 s = weak s.i s.U s.X j := (weak_eq he s.U s.X).symm
    rw [hh]
    exact ((h₂ s k hk).bound n hn).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hc) zero_le_one)

theorem box_pull (hB : 0 ≤ B) (hm : 0 < m) (j : Family) (k l : ℕ) (hk : k+l ≤ N) :
    Box l 0 (fun _ : Strip N B m => 1) (pull j k) := by
  induction k generalizing l with
  | zero => exact (box_pull_zero hB hm j).restrict (by omega) le_rfl
  | succ k ih =>
    have hd := (ih (l+1) (by omega)).drop
    apply (((box_inv hB hm).restrict (by omega : l ≤ N) le_rfl).left hd).congr
    exact fun s => s.change hm j k

theorem uniform (N : ℕ) (hB : 0 ≤ B) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Strip N B m, ∀ j k, k ≤ N →
      |spatial mhd j k s.U (graph s.X s.q)| ≤ C := by
  let P := fun z : Family × Fin (N+1) => fun C : ℝ =>
    ∀ s : Strip N B m, |spatial mhd z.1 z.2.val s.U (graph s.X s.q)| ≤ C
  have hh (z) : ∃ C, 0 ≤ C ∧ P z C := by
    obtain ⟨C,hc,h⟩ := (box_pull (N := N) hB hm z.1 z.2.val 0 (by omega)).top
    exact ⟨C,hc,fun s => (h s).trans_eq (mul_one C)⟩
  obtain ⟨C,hc,h⟩ := finite_bound hh (fun _ _ _ hab ha s => (ha s).trans hab)
  exact ⟨C,hc,fun s j k hk => h (j,⟨k,by omega⟩) s⟩

end Strip

/-- Use of the actual physical chart to pass from the mixed estimate to
a common physical spatial bound. A wall may be treated from either side. -/
theorem physical_waves (N : ℕ) (hB : 0 ≤ B) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ → ℝ) (U : Field) (b : ℝ) (K : Set State)
      (z : Point) (p : ℕ) (A ε : ℝ), Background T U b K → Below T z →
      0 ≤ ε → ε ≤ 1 → Mixed.Uniform U N p A ε B z →
      (∀ i, |α U i z| ≤ A → m ≤ Bootstrap.J (X U) (α U) i z) →
      ∀ j k, k ≤ N → |spatial mhd j k U z| ≤ C := by
  obtain ⟨C,hc,h⟩ := Strip.uniform N hB hm
  refine ⟨B+C,add_nonneg hB hc,?_⟩
  intro T U b K z p A ε bg hz he hs hu hl j k hk
  by_cases ho : Bootstrap.Exterior (α U) A z
  · exact (hu.exterior ho j k hk).trans
      ((mul_le_of_le_one_right hB (pow_le_one₀ he hs)).trans (le_add_of_nonneg_right hc))
  · unfold Bootstrap.Exterior at ho
    push_neg at ho
    obtain ⟨i,hi⟩ := ho
    have heq : graph (X U i) (Bootstrap.q (α U) i z) = z := bg.event_end i hz
    have hr : Wall.Regular mhd U (graph (X U i) (Bootstrap.q (α U) i z)) := by
      rw [heq]
      exact Entry.regular bg hz
    have hx : Local (X U i) (Bootstrap.q (α U) i z) :=
      ((bg.velocity i).travel hz).near.mono fun _ hv => hv.smooth
    let s : Strip N B m := ⟨i,U,X U i,Bootstrap.q (α U) i z,ε,p,he,hs,hx,hr,
      hl i hi.le,hu.strip i hi.le⟩
    have hb := h s j k hk
    change |spatial mhd j k U (graph (X U i) (Bootstrap.q (α U) i z))| ≤ C at hb
    rw [heq] at hb
    exact hb.trans (le_add_of_nonneg_left hB)

end
end MHDFourCusp.Physical
