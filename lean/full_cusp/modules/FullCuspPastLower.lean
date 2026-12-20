import FullCuspArcStep
import FullCuspIncomingSlope
import FullCuspPastUpper

/-!
# Lower continuity of the past by first contact with a moving tube

Fix a reference past arc. Shift the time labels by the change of its
terminal time. Around the arc put a tube whose radius grows backwards
slightly faster than the local Lipschitz constant of the velocities.

The new past is compact, so there is an earliest point in the tube.
A cluster velocity of the reference arc at that time can be matched
by an admissible velocity at the new point. A backward germ with this
velocity stays in the tube for a sequence of arbitrarily short steps.
This contradicts earliest arrival unless the prescribed time has been
reached. No differentiability of the reference arc is needed at that
particular time.
-/

namespace Cusp.FullBoundary
open Set Filter Cartesian FullAtlas
open scoped Topology ContDiff
noncomputable section

namespace Tracking
variable {n : ℕ}

/-- The margin at the end is η. -/
def width (L η b t : ℝ) := η * Real.exp ((L+1)*(b-t))

theorem width_pos {η : ℝ} (h : 0 < η) (L b t : ℝ) : 0 < width L η b t :=
  mul_pos h (Real.exp_pos _)

theorem width_step {L η b r h : ℝ} (he : 0 < η) :
    width L η b r + h*((L+1)*width L η b r) ≤ width L η b (r-h) := by
  have eq : width L η b (r-h) = width L η b r * Real.exp ((L+1)*h) := by
    unfold width
    rw [show (L+1)*(b-(r-h)) = (L+1)*(b-r)+(L+1)*h by ring,Real.exp_add,mul_assoc]
  rw [eq]
  have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L+1)*h))
    (width_pos he L b r).le
  linarith only [h']

theorem move_dist {x y p q : Space n} {h : ℝ} (hh : 0 < h) :
    dist p q ≤ dist x y + h*dist (h⁻¹ • (x-p)) (h⁻¹ • (y-q)) := by
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]
  calc
    _ = ‖(x-y) - (x-p-(y-q))‖ := by congr 1; abel
    _ ≤ _ := norm_sub_le _ _

theorem advance {γ β : ℝ → Space n} {w z x : Space n} {L η b r : ℝ}
    (he : 0 < η)
    (inside : dist x (γ r) ≤ width L η b r)
    (contact : MapClusterPt w (𝓝[>] (0:ℝ)) (fun h => h⁻¹ • (γ r - γ (r-h))))
    (close : dist w z ≤ L * width L η b r)
    (start : β 0 = x) (flow : HasDerivAt β (-z) 0) :
    ∃ᶠ h in 𝓝[>] (0:ℝ), dist (β h) (γ (r-h)) ≤ width L η b (r-h) := by
  let R := width L η b r
  have hp : 0 < R/2 := half_pos (width_pos he L b r)
  have lim : Tendsto (fun h : ℝ => h⁻¹ • (x-β h)) (𝓝[>] 0) (𝓝 z) := by
    have hh := flow.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0:ℝ) (show Ioi 0 ⊆ ({0}:Set ℝ)ᶜ from fun _ h => (ne_of_gt h)))
    simpa only [zero_add,start,← smul_neg,neg_sub,neg_neg] using hh.neg
  have often := contact.frequently (Metric.ball_mem_nhds w hp)
  have near := lim.eventually (Metric.ball_mem_nhds z hp)
  refine (often.and_eventually (near.and self_mem_nhdsWithin)).mono ?_
  rintro h ⟨h₁,h₂,h₀⟩
  have hv := Metric.mem_ball.mp h₁
  have hu := Metric.mem_ball.mp h₂
  let u := h⁻¹ • (x-β h)
  let v := h⁻¹ • (γ r - γ (r-h))
  have hdist : dist u v ≤ (L+1)*width L η b r := by
    rw [dist_comm]
    have a : dist v w < width L η b r / 2 := hv
    have c : dist z u < width L η b r / 2 := (dist_comm z u).trans_lt hu
    linarith only [dist_triangle v w z,dist_triangle v z u,a,c,close]
  exact (move_dist (x := x) (y := γ r) h₀).trans
    ((add_le_add inside (mul_le_mul_of_nonneg_left hdist (le_of_lt h₀))).trans (width_step he))

/-- Time is allowed to shift with the new endpoint. -/
theorem earliest {a b η L κ : ℝ} {γ : ℝ → Space n} {S : Set (Space n)}
    (cont : ContinuousOn γ (Icc a b)) (cp : IsCompact S)
    (point : ∃ p ∈ S, time n p = b+κ ∧ dist p (γ b) ≤ η) (hab : a ≤ b) :
    ∃ r ∈ Icc a b, ∃ x ∈ S, time n x = r+κ ∧ dist x (γ r) ≤ width L η b r ∧
      ∀ s ∈ Icc a b, ∀ y ∈ S, time n y = s+κ → dist y (γ s) ≤ width L η b s → r ≤ s := by
  let Γ := fun r => γ (max a (min b r))
  have cΓ : Continuous Γ := cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun _ => ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩)
  have agree (r : ℝ) (hr : r ∈ Icc a b) : Γ r = γ r := by
    simp [Γ,min_eq_right hr.2,max_eq_right hr.1]
  let t := fun x : Space n => time n x - κ
  have ct : Continuous t := (time n).continuous.sub continuous_const
  let K := S ∩ (t ⁻¹' Icc a b ∩ {x | dist x (Γ (t x)) ≤ width L η b (t x)})
  have ck : IsCompact K :=
    cp.inter_right ((isClosed_Icc.preimage ct).inter
      (isClosed_le (continuous_id.dist (cΓ.comp ct)) (by unfold width; fun_prop)))
  have mem {s : ℝ} {x : Space n} (hs : s ∈ Icc a b) (hx : x ∈ S)
      (clock : time n x = s+κ) (close : dist x (γ s) ≤ width L η b s) : x ∈ K := by
    have htx : t x = s := by rw [show t x = time n x - κ from rfl,clock,add_sub_cancel_right]
    refine ⟨hx,show t x ∈ Icc a b from htx.symm ▸ hs,?_⟩
    change dist x (Γ (t x)) ≤ width L η b (t x)
    rw [htx,agree _ hs]
    exact close
  obtain ⟨p,hp,hb,hp'⟩ := point
  have hpK := mem (s := b) ⟨hab,le_rfl⟩ hp hb (by simpa [width] using hp')
  obtain ⟨x,⟨hx,hx',close⟩,first⟩ := ck.exists_isMinOn ⟨p,hpK⟩ ct.continuousOn
  change t x ∈ Icc a b at hx'
  change dist x (Γ (t x)) ≤ width L η b (t x) at close
  rw [agree _ hx'] at close
  refine ⟨t x,hx',x,hx,by simp [t],close,?_⟩
  intro s hs y hy hty c
  have min : t x ≤ t y := first (mem hs hy hty c)
  simpa [t,hty] using min


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Problem n E} {M : E → LocalEnergy.Form E} {p p' : Space n}
  {γ : ℝ → Space n} {a s η L : ℝ}

theorem tube_control (vel : RegularVelocity Q) (d : Development Q)
    (hp : p ∈ d.dom) (cp : IsCompact (past Q.B d.sol p)) :
    ∃ R L : ℝ, 0 < R ∧ 1 ≤ L ∧ ∀ y ∈ past Q.B d.sol p, ∀ x ∈ d.dom, dist x y ≤ R →
      ∀ w ∈ Q.B (d.sol y), ∃ z ∈ Q.B (d.sol x), dist w z ≤ L * dist x y := by
  obtain ⟨r,hr,small⟩ := cp.exists_cthickening_subset_open d.relative
    (fun _ hy => Or.inr (d.contains_past hp hy))
  obtain ⟨σ,hσ,thick⟩ := cp.exists_isCompact_cthickening
  let K := Metric.cthickening r (past Q.B d.sol p) ∩
    (Metric.cthickening σ (past Q.B d.sol p) ∩ world n)
  have compact : IsCompact K := (thick.inter_right
    (isClosed_le continuous_const (time n).continuous)).inter_left Metric.isClosed_cthickening
  have safe : K ⊆ d.dom := fun _ h => omit_neg h.2.2 (small h.1)
  obtain ⟨L,hL,_,lip⟩ := vel.region d K compact safe
  refine ⟨min r σ,L,lt_min hr hσ,hL,?_⟩
  intro y hy x hx close w hw
  have hx' : x ∈ K := ⟨Metric.mem_cthickening_of_dist_le _ _ _ _ hy
    (close.trans (min_le_left _ _)),Metric.mem_cthickening_of_dist_le _ _ _ _ hy
    (close.trans (min_le_right _ _)),d.nonneg hx⟩
  have hy' : y ∈ K := ⟨Metric.self_subset_cthickening _ hy,Metric.self_subset_cthickening _ hy,
    d.nonneg (d.contains_past hp hy)⟩
  rw [dist_comm]
  exact lip y hy' x hx' _ hw

/-- A time inside the reference interval is reachable within the
exponential error radius, after shifting the terminal time. -/
theorem follow (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (intrinsic : ∀ v ∈ Q.Ω, Q.B v = propagation Q M v)
    (vel : RegularVelocity Q) (d : Development Q)
    (hp : p ∈ d.dom) (hp' : p' ∈ d.dom) (cp' : IsCompact (past Q.B d.sol p'))
    (ha : 0 ≤ a) (hs : s ∈ Ioc a (time n p))
    (arc : Arc Q.B d.sol γ a (time n p)) (final : γ (time n p) = p)
    (cont : ContinuousOn γ (Icc a (time n p)))
    (hη : 0 < η) (hL : 1 ≤ L)
    (lip : ∀ t ∈ Icc s (time n p), ∀ x ∈ d.dom, dist x (γ t) ≤ width L η (time n p) t →
      ∀ w ∈ Q.B (d.sol (γ t)), ∃ z ∈ Q.B (d.sol x), dist w z ≤ L * dist x (γ t))
    (initial : dist p' p ≤ η) (shift : 0 < s+(time n p'-time n p)) :
    ∃ q ∈ past Q.B d.sol p', dist q (γ s) ≤ width L η (time n p) s := by
  let b := time n p
  let κ := time n p' - b
  have hrange : MapsTo γ (Ioc a b) d.dom :=
    fun _ ht => d.contains_past hp (arc.suffix_past ha cont final ht)
  have init : ∃ y ∈ past Q.B d.sol p', time n y = b+κ ∧ dist y (γ b) ≤ η :=
    ⟨p',self_past _ _ _,by unfold κ;ring,by simpa only [b,final] using initial⟩
  obtain ⟨r,hr,x,hx,clock,inside,first⟩ := earliest (L := L)
    (cont.mono (Icc_subset_Icc_left hs.1.le)) cp' init hs.2
  rcases hr.1.eq_or_lt with h|hlt
  · rw [h]
    exact ⟨x,hx,inside⟩
  have live := d.contains_past hp' hx
  have ht : 0 < time n x := by rw [clock];exact shift.trans (add_lt_add_right hlt κ)
  obtain ⟨w,hw,cluster⟩ := arc.incoming_slope vel hrange (r := r) ⟨hs.1.trans hlt,hr.2⟩
  obtain ⟨z,hz,close⟩ := lip r hr x live inside w hw
  obtain ⟨β,base,flow,back⟩ := past_germ sys intrinsic d x live ht z hz
  have near := advance hη inside cluster
    (close.trans (mul_le_mul_of_nonneg_left inside (zero_le_one.trans hL))) base flow
  obtain ⟨h,good,⟨hh,small⟩,hβ,hc⟩ :=
    (near.and_eventually ((show ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (r-s) from
      Ioo_mem_nhdsGT (sub_pos.mpr hlt)).and back)).exists
  obtain ⟨_,_,bound,_⟩ := vel.region d _ cp' (d.contains_past hp')
  have shorter : r ≤ r-h :=
    first _ ⟨by linarith only [small],(sub_le_self r hh.le).trans hr.2⟩ _
      (past_trans bound hβ hx) (by rw [hc,clock];ring) good
  exact False.elim ((not_le_of_gt (sub_lt_self r hh)) shorter)


/-- The initial point is allowed to lie on the initial slice. First move
a little way forward on the same arc to get positive time and keep enough
space in the target neighborhood for the tracking error. -/
theorem positive_target {O : Set (Space n)} {b : ℝ} (hab : a < b)
    (cont : ContinuousOn γ (Icc a b)) (near : O ∈ 𝓝 (γ a)) :
    ∃ s ∈ Ioc a b, ∃ ε > (0:ℝ), Metric.closedBall (γ s) ε ⊆ O := by
  have tend := (cont a ⟨le_rfl,hab.le⟩).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hab))
  obtain ⟨s,hs,openO⟩ := ((show ∀ᶠ s in 𝓝[>] a, s ∈ Ioc a b from
    Ioc_mem_nhdsGT hab).and (tend.eventually (isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.mpr near)))).exists
  exact ⟨s,hs,Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp openO)⟩

end Tracking

open Tracking

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : Problem n E} {M : E → LocalEnergy.Form E}

theorem past_lower (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (intrinsic : ∀ v ∈ Q.Ω, Q.B v = propagation Q M v)
    (d : Development Q) (cp : ∀ p ∈ d.dom, IsCompact (past Q.B d.sol p))
    (p : Space n) (hp : p ∈ d.dom) (q : Space n) (hq : q ∈ past Q.B d.sol p)
    (O : Set (Space n)) (hO : O ∈ 𝓝 q) :
    ∀ᶠ p' in 𝓝[world n] p, ∃ q' ∈ past Q.B d.sol p', q' ∈ O := by
  rcases hq with rfl | ⟨γ,a,ha,hab,first,last,_,cont,arc⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds hO] with p' hp'
    exact ⟨p',self_past _ _ _,hp'⟩
  rw [← first] at hO
  obtain ⟨s,hs,ε,hε,target⟩ := positive_target hab cont hO
  have hs' := ha.trans_lt hs.1
  have vel := intrinsic_regular sys intrinsic
  obtain ⟨R,L,hR,hL,tube⟩ := tube_control vel d hp (cp p hp)
  let η := min R ε / Real.exp ((L+1)*time n p)
  have hη : 0 < η := div_pos (lt_min hR hε) (Real.exp_pos _)
  have small (t : ℝ) (ht : s ≤ t) : width L η (time n p) t ≤ min R ε := by
    have le : (L+1)*(time n p-t) ≤ (L+1)*time n p :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (hs'.le.trans ht)) (by linarith)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) hη.le).trans_eq
      (div_mul_cancel₀ _ (Real.exp_pos _).ne')
  have lip : ∀ t ∈ Icc s (time n p), ∀ x ∈ d.dom, dist x (γ t) ≤ width L η (time n p) t →
      ∀ w ∈ Q.B (d.sol (γ t)), ∃ z ∈ Q.B (d.sol x), dist w z ≤ L * dist x (γ t) := by
    intro t ht x hx close
    have pastγ := arc.suffix_past ha cont last (t := t) ⟨hs.1.trans_le ht.1,ht.2⟩
    exact tube _ pastγ _ hx (close.trans ((small _ ht.1).trans (min_le_left _ _)))
  have shift : ∀ᶠ p' in 𝓝 p, 0 < s+(time n p'-time n p) := by
    have c : Continuous (fun p' => s + (time n p'-time n p)) := by fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (by simpa using hs'))
  filter_upwards [d.near hp,mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds p hη),
    mem_nhdsWithin_of_mem_nhds shift] with p' hp' close late
  obtain ⟨x,hx,hits⟩ := follow sys intrinsic vel d hp hp' (cp p' hp') ha hs arc last cont
    hη hL lip (Metric.mem_closedBall.mp close) late
  exact ⟨x,hx,target (Metric.mem_closedBall.mpr
    (hits.trans ((small _ le_rfl).trans (min_le_right _ _))))⟩

theorem intrinsic_continuity (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (intrinsic : ∀ v ∈ Q.Ω, Q.B v = propagation Q M v)
    (d : Development Q) : PastContinuity d := by
  have vel := intrinsic_regular sys intrinsic
  exact ⟨past_upper vel d,past_lower sys intrinsic d (past_compact vel d)⟩

end
end Cusp.FullBoundary

#print axioms Cusp.FullBoundary.past_lower
#print axioms Cusp.FullBoundary.intrinsic_continuity
