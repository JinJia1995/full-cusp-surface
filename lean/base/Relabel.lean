import PlaneCell
import LevelOpen

/-!
# Changing only the label on a physical fiber

The point at which a physical field is evaluated does not change when
we change the label coordinate and keep the longitudinal position fixed.
The transverse coordinates can be reduced to a compact cell by periods.
-/
namespace Cusp.FromGraph
open Normal

variable {κ ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {a : κ} {l : D →L[ℝ] ℝ} {b : Symbols ι E} {U₀ : E} {u : D → E}

theorem fiber_shift (h : l (e a) = 1) (x : D) (d r : ℝ) :
    x + d • e a + (r - l (x + d • e a)) • e a = x + (r - l x) • e a := by
  rw [map_add,map_smul,h,smul_eq_mul,mul_one,add_assoc,← add_smul]
  rw [show d + (r-(l x+d)) = r-l x by ring]

theorem branchLabel_shift (h : l (e a) = 1) (x : D) (d r : ℝ) :
    branchLabel e a l b U₀ u (x+d • e a) r = branchLabel e a l b U₀ u x r := by
  simp only [branchLabel,fiber_shift h]

theorem branchSlope_shift (h : l (e a) = 1) (x : D) (d r : ℝ) :
    branchSlope e a l b u (x+d • e a) r = branchSlope e a l b u x r := by
  simp only [branchSlope,fiber_shift h]

end Cusp.FromGraph

namespace Cusp.SimpleWave.Axes
open Set Strip
noncomputable section

variable {ι : Type} {κ D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {θ l : D →L[ℝ] ℝ}
  {n : ℕ} {lo up : Point n} {R : ℝ} (ax : Axes e t a y θ l lo up R)

/-- Only the label coordinate is changed. Every transverse coordinate
stays on the original representative, even on a paired face. -/
theorem relabel (s : ℝ) (z : Icc lo up) (p : ℝ) (hp : p ∈ Icc (-R) R) :
    ∃ w : Icc lo up, l (ax.point s w) = p ∧
      ax.point s w = ax.point s z + (p - l (ax.point s z)) • e a := by
  let w := z.val + (p - z.val ax.k) • (Pi.single ax.k 1 : Point n)
  have hk : w ax.k = p := by simp [w]
  have hw (i) : lo i ≤ w i ∧ w i ≤ up i := by
    by_cases hi : i = ax.k
    · subst i
      rw [hk,ax.left,ax.right]
      exact hp
    · have hv : w i = z.val i := by simp [w,Pi.single_eq_of_ne hi]
      rw [hv]
      exact ⟨z.property.1 i,z.property.2 i⟩
  let u : Icc lo up := ⟨w,fun i => (hw i).1,fun i => (hw i).2⟩
  refine ⟨u,(ax.at_point s u).2.trans hk,?_⟩
  rw [(ax.at_point s z).2]
  change origin e t s + ax.L w = (origin e t s + ax.L z.val) + _
  rw [show ax.L w = ax.L z.val + (p-z.val ax.k) • e a by
    unfold w
    rw [map_add,map_smul,ax.normal],add_assoc]

def representative (u : ℝ × ℝ) (z : Icc lo up) : D :=
  ax.point u.1 z + (u.2 - l (ax.point u.1 z)) • e a

theorem representative_continuous : Continuous (Function.uncurry ax.representative) := by
  have hp : Continuous (fun w : (ℝ × ℝ) × Icc lo up => ax.point w.1.1 w.2) :=
    ax.continuous.comp (continuous_fst.fst.prodMk continuous_snd)
  exact hp.add ((continuous_fst.snd.sub (l.continuous.comp hp)).smul continuous_const)

theorem representative_coord (u : ℝ × ℝ) (z : Icc lo up) :
    (θ (ax.representative u z),l (ax.representative u z)) = u := by
  simp [representative,ax.frame.1,ax.frame.2.1,(ax.at_point u.1 z).1]

/-- Endpoints that depend only on time and label are invariant under
all translations preserving these two coordinates. -/
theorem representative_cover (U : D → E) (left right : ℝ × ℝ → ℝ)
    (h : ∀ x, ∃ z v, x = ax.representative (θ x,l x) z + v ∧ θ v = 0 ∧ l v = 0 ∧
      Function.Periodic U v) :
    ∀ x, ∃ z v, x = ax.representative (θ x,l x) z + v ∧ θ v = 0 ∧ l v = 0 ∧
      Function.Periodic U v ∧ Function.Periodic (fun w => left (θ w,l w)) v ∧
      Function.Periodic (fun w => right (θ w,l w)) v := by
  intro x
  obtain ⟨z,v,he,hθ,hl,hu⟩ := h x
  refine ⟨z,v,he,hθ,hl,hu,?_,?_⟩ <;> intro w <;> simp [hθ,hl]

set_option maxHeartbeats 2000000 in
/-- Reduce the transverse coordinates modulo their lengths, leaving
the entire longitudinal displacement to the representative map. -/
theorem representative_exists (U : D → E)
    (span : ∀ x : D, ∃ w : Point n, x = origin e t (θ x) + ax.L w)
    (periodic : ∀ i, Function.Periodic U (ax.period i)) :
    ∀ x, ∃ z v, x = ax.representative (θ x,l x) z + v ∧ θ v = 0 ∧ l v = 0 ∧
      Function.Periodic U v := by
  intro x
  obtain ⟨w,he⟩ := span x
  let m := fun i => ⌊(w i - lo i)/(up i-lo i)⌋
  let d : Point n := fun i => if i = ax.k then 0 else (m i : ℝ)*(up i-lo i)
  have dk : d ax.k = 0 := if_pos rfl
  let z := (w-d) - w ax.k • (Pi.single ax.k 1 : Point n)
  have zk : z ax.k = 0 := by simp [z,dk]
  have hz (i) : lo i ≤ z i ∧ z i ≤ up i := by
    by_cases hi : i = ax.k
    · subst i
      have h : 0 < R := by linarith only [ax.positive,ax.narrow]
      rw [zk,ax.left,ax.right]
      exact ⟨neg_nonpos.mpr h.le,h.le⟩
    · have h : 0 < up i - lo i := ax.positive.trans_le (ax.fits i)
      have ha : (m i : ℝ)*(up i-lo i) ≤ w i-lo i :=
        (le_div_iff₀ h).mp (Int.floor_le _)
      have hb : w i-lo i < ((m i : ℝ)+1)*(up i-lo i) :=
        (div_lt_iff₀ h).mp (Int.lt_floor_add_one _)
      have hzi : z i = w i - (m i : ℝ)*(up i-lo i) := by
        simp [z,d,hi,Pi.single_eq_of_ne hi]
      rw [hzi]
      constructor <;> linarith only [ha,hb]
  let u : Icc lo up := ⟨z,fun i => (hz i).1,fun i => (hz i).2⟩
  have hd : Function.Periodic U (ax.L d) := by
    have hs : (∑ i, d i • (Pi.single i 1 : Point n)) = d := by
      simpa only [← Pi.single_smul,smul_eq_mul,mul_one] using Finset.univ_sum_single d
    rw [← hs,map_sum]
    refine Finset.sum_induction _ (Function.Periodic U) (fun _ _ p q => p.add_period q) ?_ ?_
    · intro y
      rw [add_zero]
    · intro i _
      rw [map_smul]
      rcases ax.full i with hi | ⟨j,hj⟩
      · subst i
        rw [dk,zero_smul]
        intro y
        rw [add_zero]
      · subst i
        rw [show d (ax.j j) = (m (ax.j j) : ℝ)*(up (ax.j j)-lo (ax.j j)) from
          if_neg (ax.distinct j),mul_smul,Int.cast_smul_eq_zsmul]
        exact (periodic j).zsmul _
  refine ⟨u,ax.L d,?_,ax.horizontal _,(ax.read d).trans dk,hd⟩
  have hx : l x = w ax.k := by
    rw [he]
    simp [origin,ax.fixed,ax.read]
  have hu : l (ax.point (θ x) u) = 0 := (ax.at_point _ _).2.trans zk
  have hL : ax.L z = ax.L w - ax.L d - w ax.k • e a := by
    unfold z
    rw [map_sub,map_sub,map_smul,ax.normal]
  change x = ax.point (θ x) u + (l x-l (ax.point (θ x) u)) • e a + ax.L d
  rw [hu,sub_zero,hx]
  change x = origin e t (θ x) + ax.L z + w ax.k • e a + ax.L d
  rw [hL]
  exact he.trans (by abel)

end
end Cusp.SimpleWave.Axes
