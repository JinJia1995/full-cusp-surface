import ConeBase
import RegData

/-!
# Integration on the shrinking cell

The weight vanishes at both fixed ends. The differential inequality
for the weighted current is used on the moving cell. Off that cell
the entire current vanishes on a neighborhood. Only the nonnegative
density P, not the coefficient matrices, needs a continuous extension.
-/
namespace Cusp.Reg
open Entry Chain Filter Set LocalEnergy MeasureTheory Strip
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {k : Fin (n+1)}
  {e : κ → D} {t : κ} {σ : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}
  {a b : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D} {u v : D → E}

namespace Cone

variable (d : Cone lo up e t σ o L k a b) {s : ℝ}
  {Y : D → ℝ} {P : Fin (n+1) → D → ℝ} {H : ℝ}

def cut (m : ℕ) := gate d.π d.ρ a (lo k) (up k) d.ν m

omit [DecidableEq κ] [Fintype κ] in
theorem cut_eval (m : ℕ) (s : ℝ) (z : Point n) :
    d.cut m (o s + L z) =
    coneStep ((m:ℝ)*(z k - d.left s k)) * coneStep ((m:ℝ)*(d.right s k - z k)) := by
  simp only [cut,gate,d.space,d.clock,left,right,if_true]

omit [DecidableEq κ] [Fintype κ] in
theorem away (m : ℕ) {z : Point n} (hz : z ∈ Icc lo up)
    (h : z ∉ Icc (d.left s) (d.right s)) :
    d.cut m =ᶠ[𝓝 (o s + L z)] (0 : D → ℝ) := by
  rw [d.inside hz,not_and_or] at h
  let A := fun x => d.π x - (lo k + d.ν*(d.ρ x-a))
  let B := fun x => (up k - d.ν*(d.ρ x-a)) - d.π x
  rcases h with h|h
  · have ha : A (o s + L z) < 0 := by simp only [A,d.space,d.clock]; exact sub_neg.mpr (not_le.mp h)
    have ca : Continuous A := by unfold A; fun_prop
    filter_upwards [ca.continuousAt.eventually (gt_mem_nhds ha)] with x hx
    change coneStep ((m:ℝ)*A x) * coneStep ((m:ℝ)*B x) = 0
    rw [coneStep_zero (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_lt hx)),zero_mul]
  · have hb : B (o s + L z) < 0 := by simp only [B,d.space,d.clock]; exact sub_neg.mpr (not_le.mp h)
    have cb : Continuous B := by unfold B; fun_prop
    filter_upwards [cb.continuousAt.eventually (gt_mem_nhds hb)] with x hx
    change coneStep ((m:ℝ)*A x) * coneStep ((m:ℝ)*B x) = 0
    rw [coneStep_zero (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_lt hx)),mul_zero]

omit [DecidableEq κ] [Fintype κ] in
theorem cut_current (m : ℕ) {z : Point n} (hz : z ∈ Icc lo up)
    (h : z ∉ Icc (d.left s) (d.right s)) (A : D → ℝ) :
    d.cut m * A =ᶠ[𝓝 (o s + L z)] (fun _ => (0 : ℝ)) := by
  filter_upwards [d.away m hz h] with x hx
  exact (congrArg (· * A x) hx).trans (zero_mul _)

omit [DecidableEq κ] [Fintype κ] in
theorem cut_smooth (m : ℕ) {A : D → ℝ} {z : Point n} (hz : z ∈ Icc lo up)
    (h : z ∈ Icc (d.left s) (d.right s) → ContDiffAt ℝ 1 A (o s + L z)) :
    ContDiffAt ℝ 1 (d.cut m * A) (o s + L z) := by
  by_cases hs : z ∈ Icc (d.left s) (d.right s)
  · exact (gate_smooth d.π d.ρ a (lo k) (up k) d.ν m).contDiffAt.mul (h hs)
  · exact contDiffAt_const.congr_of_eventuallyEq (d.cut_current m hz hs A)

omit [DecidableEq κ] [Fintype κ] in
theorem cut_faces (m : ℕ) (hs : a ≤ s)
    (period : ∀ j, j ≠ k → ∀ z w, StripNorm.cellPair lo up j z w →
      P j (liftCell lo up o L s z) = P j (liftCell lo up o L s w))
    (j : Fin (n+1)) (z w : Icc lo up) (h : StripNorm.cellPair lo up j z w) :
    (d.cut m * P j) (liftCell lo up o L s z) = (d.cut m * P j) (liftCell lo up o L s w) := by
  have he := congrFun (show w.val = z.val + (up j - lo j) • (Pi.single j 1 : Point n) from h) k
  simp only [Pi.mul_apply,liftCell,d.cut_eval]
  by_cases hj : j = k
  · subst j
    simp at he
    have l : z.val k ≤ lo k := by linarith only [he,w.property.2 k]
    have r : up k ≤ w.val k := by linarith only [he,z.property.1 k]
    have lz := sub_nonpos.mpr (l.trans ((d.outer hs).1 k))
    have rw' := sub_nonpos.mpr (((d.outer hs).2 k).trans r)
    rw [coneStep_zero (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) lz),
      coneStep_zero (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) rw')]
    simp
  · have eq := period j hj z w h
    simp only [liftCell] at eq
    simp [Pi.single_apply,hj,Ne.symm hj] at he
    rw [he,eq]

omit [DecidableEq κ] [Fintype κ] in
theorem cut_bound (m : ℕ) {z : Point n} (hz : z ∈ Icc lo up)
    (localize : z ∈ Icc (d.left s) (d.right s) →
      let x := o s + L z
      ContDiffAt ℝ 1 Y x ∧ (∀ j, ContDiffAt ℝ 1 (P j) x) ∧ |P k x| ≤ d.ν * Y x ∧
      directional e t Y x + (∑ j, directional e (σ j) (P j) x) ≤ H * Y x) :
    directional e t (d.cut m * Y) (o s + L z) +
      (∑ j, directional e (σ j) (d.cut m * P j) (o s + L z)) ≤ H * (d.cut m * Y) (o s + L z) := by
  by_cases hs : z ∈ Icc (d.left s) (d.right s)
  · obtain ⟨hy,hp,flow,balance⟩ := localize hs
    exact gate_balance (N := m) (a := a) (l := lo k) (r := up k) k d.pt d.rt
      (fun i => (d.spatial i).1) (fun i => (d.spatial i).2) hy hp flow balance
  · have eq (A : D → ℝ) (j : κ) : directional e j (d.cut m * A) (o s + L z) = 0 := by
      rw [directional,(d.cut_current m hz hs A).fderiv_eq (𝕜 := ℝ)]
      simp
    simp only [eq,(d.cut_current m hz hs Y).eq_of_nhds,Finset.sum_const_zero,add_zero,mul_zero,le_refl]

omit [DecidableEq κ] [Fintype κ] in
theorem cut_limit (hs : s ∈ Icc a b) {f : D → ℝ} (hf : Continuous f) :
    Tendsto (fun m : ℕ => ∫ z, (d.cut m * f) (liftCell lo up o L s z) ∂Cell.cellVolume lo up)
      atTop (𝓝 (∫ z, f (o s + L z.val) ∂Cell.cellVolume (d.left s) (d.right s))) := by
  have lim := gate_limit (f := fun z => f (o s + L z)) k coneStep_smooth.continuous
    (fun _ => coneStep_zero) (fun _ => coneStep_one) (d.outer hs.1).1 (d.outer hs.1).2
    (fun i => (d.widths hs.2 i).le)
    (fun j hj => by simp [left,right,hj]) (hf.comp (continuous_const.add L.continuous))
  simp only [Pi.mul_apply,liftCell,d.cut_eval]
  exact lim

/- At a fixed scale multiply every component of the current by the
same cutoff. Then compare the weighted energy on the two slices. -/
omit [DecidableEq κ] [Fintype κ] in
theorem cut_growth {h : ℝ} (hh : h ∈ Icc a b) (hH : 0 ≤ H)
    (regular : ∀ τ ∈ Icc a h, ∀ z ∈ Icc (d.left τ) (d.right τ),
      let x := o τ + L z
      ContDiffAt ℝ 1 Y x ∧ (∀ j, ContDiffAt ℝ 1 (P j) x) ∧ |P k x| ≤ d.ν * Y x ∧
      directional e t Y x + (∑ j, directional e (σ j) (P j) x) ≤ H * Y x)
    (positive : ∀ τ ∈ Icc a h, ∀ z ∈ Icc (d.left τ) (d.right τ), 0 ≤ Y (o τ + L z))
    (period : ∀ τ ∈ Icc a h, ∀ j, j ≠ k → ∀ z w, StripNorm.cellPair lo up j z w →
      P j (liftCell lo up o L τ z) = P j (liftCell lo up o L τ w))
    (m : ℕ) :
    (∫ z, (d.cut m * Y) (liftCell lo up o L h z) ∂Cell.cellVolume lo up) ≤
      Real.exp (H * (h-a)) *
        ∫ z, (d.cut m * Y) (liftCell lo up o L a z) ∂Cell.cellVolume lo up := by
  let X := liftCell lo up o L
  have hY (τ) (hτ : τ ∈ Icc a h) (z) : ContDiffAt ℝ 1 (d.cut m * Y) (X τ z) :=
    d.cut_smooth m z.property fun hz => (regular τ hτ z.val hz).1
  have hP (τ) (hτ : τ ∈ Icc a h) (j z) : ContDiffAt ℝ 1 (d.cut m * P j) (X τ z) :=
    d.cut_smooth m z.property fun hz => (regular τ hτ z.val hz).2.1 j
  refine energy_integral (e := e) (t := t) (σ := σ) (F := fun j => d.cut m * P j)
    hY hP d.cell.chart (fun τ _ z => (d.cell.time τ).add_const (L z.val)) ?_ ?_ hH ?_
    h ⟨hh.1,le_rfl⟩
  · intro τ hτ
    have ht := Ico_subset_Icc_self hτ
    exact flux_zero (o := o τ) (L := L) (fun j => (d.cell.widths j).le)
      (fun _ => rfl) d.cell.normal (hP τ ht) (d.cut_faces m hτ.1 (period τ ht))
  · intro τ hτ z
    exact d.cut_bound m z.property (regular τ (Ico_subset_Icc_self hτ) z.val)
  · intro τ hτ z
    by_cases hz : z.val ∈ Icc (d.left τ) (d.right τ)
    · exact mul_nonneg (gate_nonneg d.π d.ρ a (lo k) (up k) d.ν m _) (positive τ hτ z.val hz)
    · exact le_of_eq (d.cut_current m z.property hz Y).eq_of_nhds.symm

end Cone

namespace System
variable (s : System e t σ C B F K N)
  (d : Cone lo up e t σ o L k a b)

set_option maxHeartbeats 3000000 in
theorem cone_conditional :
    ∃ G : ℝ, 0 < G ∧ ∀ (u v : D → E) (h : ℝ), h ∈ Icc a b →
      (∀ τ ∈ Icc a h, ∀ z ∈ Icc (d.left τ) (d.right τ), s.At u v (o τ + L z)) →
      (∀ τ ∈ Icc a h, ∀ z ∈ Icc (d.left τ) (d.right τ), ∀ p,
        |F k (u (o τ + L z)) p p| ≤ d.ν * B (u (o τ + L z)) p p) →
      Cone.Transverse lo up o L k a b u v →
      d.movingMass N u v h ≤ G * d.movingMass N u v a := by
  obtain ⟨H,hH,pt⟩ := s.local_bound
  let G := (Real.exp (H*(b-a)) * s.upper) / s.lower
  have hG : 0 ≤ G := div_nonneg (mul_nonneg (Real.exp_pos _).le s.up) s.pos.le
  refine ⟨1+G,add_pos_of_pos_of_nonneg zero_lt_one hG,?_⟩
  intro u v h hh good speed sides
  let X := liftCell lo up o L
  let Y := total e t N B u v
  let P := fun j => total e t N (F j) u v
  let f := spatialDensity e t N u v
  let μ := Cell.cellVolume lo up
  have reg (τ) (hτ : τ ∈ Icc a h) (z) (hz : z ∈ Icc (d.left τ) (d.right τ)) :
      let x := o τ + L z
      ContDiffAt ℝ 1 Y x ∧ (∀ j, ContDiffAt ℝ 1 (P j) x) ∧ |P k x| ≤ d.ν * Y x ∧
      directional e t Y x + (∑ j, directional e (σ j) (P j) x) ≤ H * Y x := by
    have p := good τ hτ z hz
    exact ⟨total_smooth e t N (s.hB _ p.here) p.hu p.hv,
      fun j => total_smooth e t N (s.hF j _ p.here) p.hu p.hv,
      total_flux (speed τ hτ z hz),pt p⟩
  have pos (τ) (hτ : τ ∈ Icc a h) (z) (hz : z ∈ Icc (d.left τ) (d.right τ)) :
      0 ≤ Y (o τ + L z) :=
    (mul_nonneg s.pos.le (spatialDensity_nonneg _ _ _ _ _ _)).trans (good τ hτ z hz).compare.1
  have per (τ) (hτ : τ ∈ Icc a h) (j) (hj : j ≠ k) (z w)
      (hw : StripNorm.cellPair lo up j z w) : P j (X τ z) = P j (X τ w) := by
    obtain ⟨hu,hv⟩ := sides τ ⟨hτ.1,hτ.2.trans hh.2⟩ j hj z w hw
    exact total_translate hu hv
  have growth := d.cut_growth hh hH reg pos per
  have inn : d.left a ∈ Icc (d.left a) (d.right a) :=
    ⟨le_rfl,fun i => (d.widths d.times i).le⟩
  have init := good a ⟨le_rfl,hh.1⟩ _ inn
  have cf : Continuous f := spatial_cont e t N init.hu init.hv
  let I := fun τ (m : ℕ) => ∫ z, (d.cut m * f) (X τ z) ∂μ
  have ar (τ) (ht : τ ∈ Icc a h) (m : ℕ) :
      s.lower * I τ m ≤ (∫ z, (d.cut m * Y) (X τ z) ∂μ) ∧
      (∫ z, (d.cut m * Y) (X τ z) ∂μ) ≤ s.upper * I τ m := by
    have hx : Continuous (X τ) := d.cell.chart.comp (continuous_const.prodMk continuous_id)
    have ic : Continuous (d.cut m) := (gate_smooth d.π d.ρ a (lo k) (up k) d.ν m).continuous
    have i₁ := Spatial.integrable_slice μ ((ic.mul cf).comp hx)
    have i₂ := Spatial.integrable_slice μ (f := fun z => (d.cut m * Y) (X τ z))
      (continuous_iff_continuousAt.mpr fun z =>
        (d.cut_smooth (s := τ) (A := Y) m z.property fun hz => (reg τ ht z.val hz).1).continuousAt.comp
          (x := z) hx.continuousAt)
    have bounds (z : Icc lo up) :
        s.lower * (d.cut m * f) (X τ z) ≤ (d.cut m * Y) (X τ z) ∧
        (d.cut m * Y) (X τ z) ≤ s.upper * (d.cut m * f) (X τ z) := by
      by_cases hz : z.val ∈ Icc (d.left τ) (d.right τ)
      · have non : 0 ≤ d.cut m (X τ z) := gate_nonneg d.π d.ρ a (lo k) (up k) d.ν m _
        have eq := (good τ ht z.val hz).compare
        simp only [Pi.mul_apply]
        rw [mul_left_comm s.lower,mul_left_comm s.upper]
        exact ⟨mul_le_mul_of_nonneg_left eq.1 non,mul_le_mul_of_nonneg_left eq.2 non⟩
      · have eq : d.cut m (X τ z) = 0 := (d.away m z.property hz).eq_of_nhds
        simp [eq]
    unfold I
    rw [← integral_const_mul,← integral_const_mul]
    exact ⟨integral_mono (i₁.const_mul _) i₂ (fun z => (bounds z).1),
      integral_mono i₂ (i₁.const_mul _) (fun z => (bounds z).2)⟩
  have ex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hh.2 a) hH)
  have bound : s.lower * d.movingMass N u v h ≤
      Real.exp (H*(b-a)) * (s.upper * d.movingMass N u v a) := by
    refine le_of_tendsto_of_tendsto'
      ((d.cut_limit hh cf).const_mul s.lower)
      (((d.cut_limit (s := a) ⟨le_rfl,d.times⟩ cf).const_mul s.upper).const_mul _) ?_
    intro m
    exact (ar h ⟨hh.1,le_rfl⟩ m).1.trans ((growth m).trans
      (mul_le_mul ex (ar a ⟨le_rfl,hh.1⟩ m).2
        (integral_nonneg fun z => by
          have hz : z.val ∈ Icc (d.left a) (d.right a) := by
            rw [d.start.1,d.start.2]; exact z.property
          exact mul_nonneg (gate_nonneg d.π d.ρ a (lo k) (up k) d.ν m _) (pos a ⟨le_rfl,hh.1⟩ z.val hz))
        (Real.exp_pos _).le))
  have h₀ : 0 ≤ d.movingMass N u v a := integral_nonneg fun _ => spatialDensity_nonneg _ _ _ _ _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one : G ≤ 1+G) h₀)
  unfold G
  rw [div_mul_eq_mul_div,le_div_iff₀' s.pos,mul_assoc]
  exact bound

end System

end
end Cusp.Reg

/-!
# Closing the comparison without a condition at the longitudinal ends

We use the final cell for the embedding constant, with a different
translate for each point. The first exit argument uses the mass of
the entire cell at the current time.
-/
namespace Cusp.Reg
open Entry Chain Filter Set LocalEnergy MeasureTheory Strip
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {k : Fin (n+1)}
  {e : κ → D} {t : κ} {σ : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}
  {a b : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D} {u v : D → E}

namespace System

variable (s : System e t σ C B F K N)

/-- These assumptions concern the equations and the reference, with no
smallness condition on the actual solution at positive times. -/
structure Free (lo up : Point n) (o : ℝ → D) (L : Point n →L[ℝ] D)
    (a b r : ℝ) (u v : D → E) : Prop where
  hu : ContDiff ℝ ∞ u
  hv : ContDiff ℝ ∞ v
  left : ∀ τ ∈ Icc a b, ∀ z, Solves e t σ C u (liftCell lo up o L τ z)
  right : ∀ τ ∈ Icc a b, ∀ z, Solves e t σ C v (liftCell lo up o L τ z)
  margin : ∀ τ ∈ Icc a b, ∀ z, Metric.closedBall (v (liftCell lo up o L τ z)) r ⊆ s.W
  ref : ∀ τ ∈ Icc a b, ∀ z, ∀ α : List κ, α.length ≤ N+2 → t ∉ α →
    ‖mixed e α v (liftCell lo up o L τ z)‖ + r ≤ s.L

variable {s} {r τ : ℝ}

omit [DecidableEq κ] [Fintype κ] in
theorem Free.at_of_close (p : s.Free lo up o L a b r u v)
    (hr : 0 < r) (hk : K ≤ N) (hτ : τ ∈ Icc a b) (z : Icc lo up)
    (close : ∀ α : List κ, α.length ≤ K+1 → t ∉ α →
      ‖mixed e α u (liftCell lo up o L τ z) - mixed e α v (liftCell lo up o L τ z)‖ ≤ r) :
    s.At u v (liftCell lo up o L τ z) := by
  refine ⟨p.hu,p.hv,p.margin τ hτ z ?_,p.margin τ hτ z (Metric.mem_closedBall_self hr.le),
    p.left τ hτ z,p.right τ hτ z,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_eq_norm]
    exact close [] (by simp) (by simp)
  · intro α ha ht
    have h := p.ref τ hτ z α (by omega) ht
    have step := add_le_add (close α ha ht)
      (le_refl ‖mixed e α v (liftCell lo up o L τ z)‖)
    rw [add_comm _ r] at h
    refine le_trans ?_ (step.trans h)
    simpa only [sub_add_cancel] using norm_add_le
      (mixed e α u (liftCell lo up o L τ z) - mixed e α v (liftCell lo up o L τ z))
      (mixed e α v (liftCell lo up o L τ z))
  · intro α ha ht
    exact (le_add_of_nonneg_right hr.le).trans (p.ref τ hτ z α ha ht)

variable (s : System e t σ C B F K N)
variable (d : Cone lo up e t σ o L k a b)

set_option maxHeartbeats 2500000 in
theorem cone_comparison [CompleteSpace E] (speed : s.Speed k d.ν)
    (hN : K + Weights.sob (n+1) ≤ N) (hr : 0 < r) :
    ∃ G ε : ℝ, 0 < G ∧ 0 < ε ∧ ∀ (u v : D → E),
      s.Free lo up o L a b r u v →
      Cone.Transverse lo up o L k a b u v →
      mass e t N lo up o L u v a ≤ ε →
      ∀ τ ∈ Icc a b, d.movingMass N u v τ ≤ G * mass e t N lo up o L u v a ∧
        ∀ z ∈ Icc (d.left τ) (d.right τ), s.At u v (o τ + L z) := by
  obtain ⟨A,hA,embed⟩ := cone_low_uniform (E := E) (d.widths le_rfl)
    L e t σ s.spatial d.cell.normal hN
  obtain ⟨G,hG,est⟩ := s.cone_conditional d
  let δ := (r / (1+A))^2
  have hδ : 0 < δ := by unfold δ; positivity
  let ε := δ/(2+G)
  have hε : 0 < ε := div_pos hδ (by positivity)
  refine ⟨G,ε,hG,hε,?_⟩
  intro u v p sides hi
  rw [← d.start_mass N u v] at hi
  let f := d.movingMass N u v
  have first : f a < δ := lt_of_le_of_lt hi (by
    change δ/(2+G) < δ
    exact div_lt_self hδ (by linarith))
  have next : G * f a < δ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi hG.le) ?_
    change G * (δ/(2+G)) < δ
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2+G), mul_comm G]
    exact mul_lt_mul_of_pos_left (by linarith) hδ
  have good (τ) (hτ : τ ∈ Icc a b) (h : f τ ≤ δ) (z : Point n)
      (hz : z ∈ Icc (d.left τ) (d.right τ)) : s.At u v (o τ + L z) := by
    have wide : z ∈ Icc lo up := ⟨(d.outer hτ.1).1.trans hz.1,hz.2.trans (d.outer hτ.1).2⟩
    refine p.at_of_close hr (by omega) hτ ⟨z,wide⟩ ?_
    intro α hα ht
    have hp : A * Real.sqrt (f τ) ≤ r := by
      have h₁ := Real.sqrt_le_sqrt h
      unfold δ at h₁
      rw [Real.sqrt_sq (by positivity : 0 ≤ r/(1+A))] at h₁
      refine (mul_le_mul_of_nonneg_left h₁ hA).trans ?_
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 1+A),mul_comm A]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr.le
    exact (embed _ _ (d.nested hτ.2).1 (d.nested hτ.2).2 (o τ)
      u v p.hu p.hv α hα ht ⟨z,hz⟩).trans hp
  have run (h) (hh : h ∈ Icc a b) (pre : ∀ τ ∈ Icc a h, f τ ≤ δ) : f h ≤ G * f a :=
    est u v h hh (fun τ hτ => good τ ⟨hτ.1,hτ.2.trans hh.2⟩ (pre τ hτ))
      (fun τ hτ z hz => speed _ (good τ ⟨hτ.1,hτ.2.trans hh.2⟩ (pre τ hτ) z hz).here)
      sides
  have ho : Continuous o := continuous_iff_continuousAt.mpr fun τ => (d.cell.time τ).continuousAt
  have cont : Continuous f := cone_integral_cont (f := fun τ z =>
    spatialDensity e t N u v (o τ + L z)) d.motion.1 d.motion.2
    ((spatial_cont e t N p.hu p.hv).comp
      ((ho.comp continuous_fst).add (L.continuous.comp continuous_snd)))
  have bound := prevent_exit d.times cont.continuousOn hδ first next run
  intro τ hτ
  rw [← d.start_mass N u v]
  exact ⟨bound τ hτ,good τ hτ ((bound τ hτ).trans next.le)⟩

end System

end
end Cusp.Reg

/-!
# Finite propagation in a bounded part of either exterior

The propagation speed is tested on the first field only. Bounds
on the derivatives of the other field follow by compactness on
each closed time interval. They enter the exponential factor, which
multiplies zero. The two data need agree only at the starting time.
-/
namespace Cusp.Reg
open Entry Chain Filter Set LocalEnergy MeasureTheory Strip
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {k : Fin (n+1)}
  {e : κ → D} {t : κ} {σ : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}
  {a b : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D} {u v : D → E}

namespace Cone

variable (d : Cone lo up e t σ o L k a b)

include d in
theorem derivatives (N : ℕ) (hu : ContDiff ℝ ∞ u) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ τ ∈ Icc a b, ∀ z ∈ Icc lo up, ∀ α : List κ, α.length ≤ N →
      t ∉ α → ‖mixed e α u (o τ + L z)‖ ≤ R := by
  let W := ↥(Cell.spatialWords t N)
  let X : Icc a b × Icc lo up → D := fun w => o w.1.val + L w.2.val
  have ho : Continuous o := continuous_iff_continuousAt.mpr fun τ => (d.cell.time τ).continuousAt
  have hx : Continuous X :=
    (ho.comp (continuous_subtype_val.comp continuous_fst)).add
      (L.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have bound (α : W) := (isCompact_range hx).exists_bound_of_continuousOn
    (Composition.smooth e α.val hu).continuous.continuousOn
  choose R hR using bound
  refine ⟨∑ α, |R α|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro τ hτ z hz α ha ht
  let i : W := ⟨α,Cell.mem_spatialWords.mpr ⟨ha,ht⟩⟩
  have p := hR i _ (mem_range_self (f := X) (⟨τ,hτ⟩,⟨z,hz⟩))
  exact (p.trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |R j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end Cone

theorem mass_zero_of_trace (N : ℕ) (wide : ∀ i, lo i < up i)
    (span : ∀ j, j ≠ t → ∃ w, L w = e j) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (same : ∀ z ∈ Icc lo up, u (o a + L z) = v (o a + L z)) :
    mass e t N lo up o L u v a = 0 := by
  have eq (z : Icc lo up) : spatialDensity e t N u v (o a + L z.val) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro α ha
    rw [slice_words_Icc (o := o a) span hu hv wide same α
      (Cell.mem_spatialWords.mp ha).2 z.val z.property]
    simp
  unfold mass
  simp only [eq,integral_zero]

theorem trace_of_mass_le_zero (wide : ∀ i, lo i < up i)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : mass e t N lo up o L u v a ≤ 0) :
    ∀ z ∈ Icc lo up, u (o a + L z) = v (o a + L z) := by
  have nn : 0 ≤ mass e t N lo up o L u v a :=
    integral_nonneg fun _ => spatialDensity_nonneg _ _ _ _ _ _
  let f := fun z => spatialDensity e t N u v (o a + L z)
  have hf : Continuous f := (spatial_cont e t N hu hv).comp (continuous_const.add L.continuous)
  have zero := cell_zero_of_integral_zero wide hf.continuousOn
    (fun _ _ => spatialDensity_nonneg _ _ _ _ _ _) (le_antisymm h nn)
  intro z hz
  have he : ([] : List κ) ∈ Cell.spatialWords t (N+1) :=
    Cell.mem_spatialWords.mpr ⟨by simp,by simp⟩
  have small : ‖u (o a + L z) - v (o a + L z)‖^2 ≤ 0 :=
    (Finset.single_le_sum
      (f := fun α => ‖mixed e α u (o a + L z) - mixed e α v (o a + L z)‖^2)
      (fun _ _ => sq_nonneg _) he).trans_eq (zero z hz)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm small (sq_nonneg _))))

namespace System
variable (s : System e t σ C B F K N)
  (d : Cone lo up e t σ o L k a b)

set_option maxHeartbeats 2300000 in
theorem propagate
    (span : ∀ j, j ≠ t → ∃ w, L w = e j) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (sides : Cone.Transverse lo up o L k a b u v)
    (same : ∀ z ∈ Icc lo up, u (o a + L z) = v (o a + L z))
    (phys : ∀ τ ∈ Icc a b, ∀ z ∈ Icc (d.left τ) (d.right τ),
      let x := o τ + L z
      u x ∈ s.W ∧ v x ∈ s.W ∧ Solves e t σ C u x ∧ Solves e t σ C v x ∧
      ∀ p, |F k (u x) p p| ≤ d.ν * B (u x) p p) :
    ∀ τ ∈ Icc a b, ∀ z ∈ Icc (d.left τ) (d.right τ), u (o τ + L z) = v (o τ + L z) := by
  obtain ⟨R,hR,h₁⟩ := d.derivatives (K+1) hu
  obtain ⟨S,hS,h₂⟩ := d.derivatives (N+2) hv
  let w : System e t σ C B F K N := {s with L := R+S, nonneg := add_nonneg hR hS}
  obtain ⟨G,_,est⟩ := w.cone_conditional d
  have zero := mass_zero_of_trace (o := o) (a := a) N d.cell.widths span hu hv same
  intro τ hτ
  apply trace_of_mass_le_zero (o := o) (a := τ) (e := e) (t := t) (N := N) (d.widths hτ.2) hu hv
  have reach (r) (hr : r ∈ Icc a τ) (z) (hz : z ∈ Icc (d.left r) (d.right r)) :=
    phys r ⟨hr.1,hr.2.trans hτ.2⟩ z hz
  have good (r) (hr : r ∈ Icc a τ) (z) (hz : z ∈ Icc (d.left r) (d.right r)) :
      w.At u v (o r + L z) := by
    obtain ⟨p,q,i,j,_⟩ := reach r hr z hz
    have ht : r ∈ Icc a b := ⟨hr.1,hr.2.trans hτ.2⟩
    have inb : z ∈ Icc lo up := ⟨(d.outer hr.1).1.trans hz.1,hz.2.trans (d.outer hr.1).2⟩
    exact ⟨hu,hv,p,q,i,j,
      fun α ha hn => (h₁ r ht z inb α ha hn).trans (le_add_of_nonneg_right hS),
      fun α ha hn => (h₂ r ht z inb α ha hn).trans (le_add_of_nonneg_left hR)⟩
  have h := est u v τ hτ good (fun r hr z hz => (reach r hr z hz).2.2.2.2) sides
  rw [d.start_mass,zero,mul_zero] at h
  exact h

end System

end
end Cusp.Reg
