import FullCuspDistance

/-!
# A finite backward step with a fixed velocity

The one-sided estimates for distance allow the velocity to depend
on the point. For averaging, a single direction must work for all
points in a small ball. Transfer the chosen velocity to a point of
the ball and use the Lipschitz estimate for distance to change it
back. Continuous induction turns the pointwise infinitesimal
inequality into a bound on a whole short segment. The available
length of each infinitesimal step need not be uniform.
-/
namespace Cusp.FullBoundary.Distance
open Set Filter Cartesian FullAtlas
open scoped Topology
noncomputable section

theorem backward {F : ℝ → ℝ} (c : Continuous F) {t K : ℝ} (ht : 0 ≤ t)
    (step : ∀ s ∈ Ico 0 t, ∀ᶠ ε in 𝓝[>] (0:ℝ), F (s+ε) ≤ F s + ε*K) :
    F t ≤ F 0 + t*K := by
  let S := {s : ℝ | F s ≤ F 0 + s*K}
  have closed : IsClosed S := isClosed_le c (continuous_const.add (continuous_id.mul continuous_const))
  have base : 0 ∈ S := by simp [S]
  apply (closed.inter isClosed_Icc).Icc_subset_of_forall_exists_gt base _ (right_mem_Icc.mpr ht)
  intro s hs u hu
  have gt : s < u := hu
  have local' : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc 0 (u-s) := Ioc_mem_nhdsGT (sub_pos.mpr gt)
  obtain ⟨ε,hh,he⟩ := (local'.and (step s hs.2)).exists
  have h0 : F s ≤ F 0 + s*K := hs.1
  refine ⟨s+ε,?_,by linarith only [hh.1],by linarith only [hh.2]⟩
  change F (s+ε) ≤ F 0+(s+ε)*K
  linarith only [he,h0]

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Problem n E} {d : Development P} {p : Space n} (h : Distance d p)

/-- The time coordinate is contracted towards the middle of the
slab by a fraction θ. Its movement is at most half the length τ. -/
structure Gauge (h : Distance d p) where
  θ : ℝ
  c : ℝ
  pos : 0 < θ
  short : θ < 1
  room : 0 < c
  budget : θ + 2*h.L*(θ*time n p) ≤ c/4
  endpt : 0 < time n p

namespace Gauge
variable {h} (u : Gauge h)

def τ := u.θ * time n p

def move (x : Space n) := x + (u.θ * (time n p/2 - time n x)) • e (none : Index n)
def adjust (w : Space n) := w - u.θ • e (none : Index n)

theorem length_pos : 0 < u.τ := mul_pos u.pos u.endpt

theorem small : h.L*u.τ ≤ u.c/4 := by
  have a : 0 ≤ h.L * (u.θ * time n p) := (mul_pos h.pos u.length_pos).le
  unfold τ
  linarith only [u.budget,a,u.pos]

theorem time_lip (x y : Space n) : |time n x-time n y| ≤ dist x y := by
  rw [← Real.dist_eq]
  exact dist_le_pi_dist _ _ none

theorem unit_time : time n (e (none : Index n)) = 1 := by simp [time,e]

theorem unit_norm : ‖e (none : Index n)‖ = 1 := by simp [e,Pi.norm_single]

theorem shift {x : Space n} (hx : time n x ∈ Icc 0 (time n p)) :
    dist (u.move x) x ≤ u.τ/2 := by
  rw [move,dist_eq_norm,add_sub_cancel_left,norm_smul,unit_norm,mul_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos u.pos]
  rw [τ,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨by linarith only [hx.2],by linarith only [hx.1]⟩) u.pos.le

theorem margin {x : Space n} (hx : time n x ∈ Icc 0 (time n p)) :
    u.τ/2 ≤ time n (u.move x) ∧ time n (u.move x) ≤ time n p - u.τ/2 := by
  rw [move,map_add,map_smul,unit_time,smul_eq_mul,mul_one,τ]
  constructor <;> nlinarith only [hx.1,hx.2,u.short,u.endpt]

theorem internal {x z : Space n} (hx : time n x ∈ Icc 0 (time n p))
    (hz : dist z (u.move x) < u.τ/2) :
    time n z ∈ Ioo 0 (time n p) ∧ dist x z ≤ u.τ := by
  obtain ⟨lo,hi⟩ := abs_lt.mp ((time_lip z _).trans_lt hz)
  obtain ⟨left,right⟩ := u.margin hx
  refine ⟨⟨by linarith only [lo,left],by linarith only [hi,right]⟩,?_⟩
  rw [dist_comm x z]
  exact (dist_triangle z (u.move x) x).trans (by linarith only [hz,u.shift hx])

theorem parallel (x : Space n) {w : Space n} (hw : time n w = 1) (s : ℝ) :
    u.move (x - s • w) = u.move x - s • u.adjust w := by
  simp only [move,adjust,map_sub,map_smul,smul_eq_mul,hw,mul_one]
  module

theorem shift_velocity (w : Space n) : dist (u.adjust w) w = u.θ := by
  rw [adjust,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,
    norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos u.pos]

theorem frozen {x z w : Space n} (hx : time n x ∈ Icc 0 (time n p))
    (room : h.D x + u.c < h.r) (hw : w ∈ P.B (d.sol x))
    (hz : dist z (u.move x) < u.τ/2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), h.D (z - ε • u.adjust w) ≤
      h.D z + ε * (h.L * (h.D x + u.c/2)) := by
  obtain ⟨zt,dz⟩ := u.internal hx hz
  have center : h.D x < h.r := by linarith only [room,u.room]
  have change : h.D z ≤ h.D x + h.L*u.τ := by
    have q := (h.lip _ hx _ (Ioo_subset_Icc_self zt)).trans
      (mul_le_mul_of_nonneg_left dz h.pos.le)
    rw [Real.dist_eq] at q
    linarith only [(abs_le.mp q).1]
  have near : h.D z < h.r := by linarith only [room,u.small,change,u.room]
  obtain ⟨v,hv,close⟩ := h.transfer x hx center z (Ioo_subset_Icc_self zt) near w hw
  have dv : dist (u.adjust w) v ≤ u.θ + h.L*u.τ := by
    apply (dist_triangle _ w _).trans
    rw [u.shift_velocity]
    exact add_le_add le_rfl (close.trans (mul_le_mul_of_nonneg_left dz h.pos.le))
  have open' (a : Space n) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      time n (z - ε • a) ∈ Ioo 0 (time n p) := by
    have line : Continuous (fun t : ℝ => time n (z-t • a)) :=
      (time n).continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))
    apply (line.continuousAt.continuousWithinAt (s := Ioi (0:ℝ))).eventually
    simpa only [zero_smul,sub_zero] using isOpen_Ioo.mem_nhds zt
  have step := h.step z (Ioo_subset_Ioc_self zt) near v hv (h.L*(u.c/4))
    (mul_pos h.pos (by linarith only [u.room]))
  filter_upwards [step,open' (u.adjust w),open' v,self_mem_nhdsWithin] with ε he h₁ h₂ he₀
  have eps : 0 < ε := he₀
  have q := h.lip _ (Ioo_subset_Icc_self h₁) _ (Ioo_subset_Icc_self h₂)
  rw [Real.dist_eq,dist_sub_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos eps] at q
  have budget : h.D z + u.c/4 + dist (u.adjust w) v ≤ h.D x + u.c/2 := by
    unfold τ at change dv
    linarith only [change,dv,u.budget]
  have tot := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left budget h.pos.le) eps.le
  linarith only [(abs_le.mp q).2,he,tot]

theorem increment {x z w : Space n} (hx : time n x ∈ Icc 0 (time n p))
    (room : h.D x + u.c < h.r) (hw : w ∈ P.B (d.sol x))
    (hz : dist z (u.move x) < u.τ/4) {s : ℝ} (hs : 0 ≤ s)
    (short : s*‖u.adjust w‖ < u.τ/4) :
    h.D (z - s • u.adjust w) ≤ h.D z + s * (h.L * (h.D x + u.c/2)) := by
  let F := fun t : ℝ => h.D (z - t • u.adjust w)
  have cont : Continuous F :=
    h.cont.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have zero : F 0 = h.D z := by simp [F]
  rw [← zero]
  apply backward cont hs
  intro t ht
  have near : dist (z-t • u.adjust w) (u.move x) < u.τ/2 := by
    apply (dist_triangle _ z _).trans_lt
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg ht.1]
    linarith only [hz,short,mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg (u.adjust w))]
  filter_upwards [u.frozen hx room hw near] with ε he
  unfold F
  rw [add_smul,← sub_sub]
  exact he

end Gauge
end
end Cusp.FullBoundary.Distance

#print axioms Cusp.FullBoundary.Distance.Gauge.increment
