import FullCuspDistance
import FullCuspArcStep

namespace Cusp.FullBoundary
open Set Filter Cartesian FullAtlas MeasureTheory Metric
open scoped Topology ContDiff
noncomputable section

variable {n : ℕ} {E : Type} {B : E → Set (Space n)} {v : Space n → E}
  {L s t : ℝ} {r q p : Space n}

/-- Any two causally related endpoints obey the speed bound, even
when the earlier endpoint is on the initial slice. -/
theorem past_travel (bound : ∀ x ∈ past B v p, ∀ w ∈ B (v x), ‖w‖ ≤ L)
    (hq : q ∈ past B v p) : dist p q ≤ L * (time n p - time n q) := by
  rcases hq with rfl|⟨γ,a,ha,hab,rfl,hp,ta,cc,hγ⟩
  · simp
  have h := hγ.closed_speed_bound cc
    (fun _ ht => bound _ (hγ.suffix_past ha cc hp ht)) le_rfl hab.le le_rfl
  rw [hp] at h
  rw [ta]
  exact h

theorem past_advance (bound : ∀ x ∈ past B v p, ∀ w ∈ B (v x), ‖w‖ ≤ L)
    (hq : q ∈ past B v p) (ht : t ∈ Icc (time n q) (time n p)) :
    ∃ z ∈ past B v p, time n z = t ∧ dist q z ≤ L * dist (time n q) t := by
  rcases ht.1.eq_or_lt with eq|lt
  · exact ⟨q,hq,eq,by simp [eq]⟩
  rcases hq with rfl|⟨γ,a,ha,hab,rfl,hp,ta,cc,hγ⟩
  · exact False.elim (not_lt_of_ge ht.2 lt)
  have live : t ∈ Ioc a (time n p) := ⟨ta ▸ lt,ht.2⟩
  refine ⟨_,hγ.suffix_past ha cc hp live,hγ.time_eq t live,?_⟩
  rw [dist_comm,dist_comm (time n _),Real.dist_eq,abs_of_pos (sub_pos.mpr lt),ta]
  exact hγ.closed_speed_bound cc
    (fun _ h => bound _ (hγ.suffix_past ha cc hp h)) le_rfl live.1.le ht.2

/-- For the earlier slices compactness of the single past under
consideration suffices. Minimize time in a truncated cone about q.
A noninitial minimizer can be moved a little further into the past. -/
theorem past_retreat (cp : IsCompact (past B v p))
    (bound : ∀ x ∈ past B v p, ∀ w ∈ B (v x), ‖w‖ ≤ L)
    (move : ∀ x ∈ past B v p, 0 < time n x → ∀ s < time n x,
      ∃ y ∈ past B v x, time n y ∈ Ico s (time n x))
    (hq : q ∈ past B v p) (ht : t ∈ Icc 0 (time n q)) :
    ∃ z ∈ past B v p, time n z = t ∧ dist q z ≤ L * dist (time n q) t := by
  let K := past B v p ∩ {x | t ≤ time n x ∧ dist q x ≤ L * (time n q - time n x)}
  have compact : IsCompact K := cp.inter_right
    ((isClosed_le continuous_const (time n).continuous).inter
      (isClosed_le (continuous_const.dist continuous_id)
        (continuous_const.mul (continuous_const.sub (time n).continuous))))
  have mem : q ∈ K := ⟨hq,ht.2,by simp⟩
  obtain ⟨x,hx,hmin⟩ := compact.exists_isMinOn ⟨q,mem⟩ (time n).continuous.continuousOn
  have tx : time n x = t := by
    rcases hx.2.1.eq_or_lt with eq|lt
    · exact eq.symm
    obtain ⟨y,hy,ty⟩ := move _ hx.1 (ht.1.trans_lt lt) t lt
    have bound' : ∀ z ∈ past B v x, ∀ w ∈ B (v z), ‖w‖ ≤ L :=
      fun _ hz => bound _ (past_trans bound hz hx.1)
    have mem' : y ∈ K := by
      refine ⟨past_trans bound hy hx.1,ty.1,(dist_triangle _ x _).trans ?_⟩
      have leg := add_le_add hx.2.2 (past_travel bound' hy)
      exact leg.trans_eq (by ring)
    exact False.elim (not_le_of_lt ty.2 (hmin mem'))
  refine ⟨x,hx.1,tx,?_⟩
  simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2),tx] using hx.2.2

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Problem n E}

def Germ (d : Development P) : Prop :=
  ∀ x ∈ d.dom, 0 < time n x → ∀ w ∈ P.B (d.sol x),
    ∃ γ : ℝ → Space n, γ 0 = x ∧ HasDerivAt γ (-w) 0 ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), γ r ∈ past P.B d.sol x ∧ time n (γ r) = time n x - r

theorem Germ.move {d : Development P} (g : Germ d)
    (alive : ∀ u ∈ P.Ω, (P.B u).Nonempty)
    (hp : p ∈ d.dom) (x) (hx : x ∈ past P.B d.sol p) (ht : 0 < time n x)
    (s : ℝ) (hs : s < time n x) : ∃ y ∈ past P.B d.sol x, time n y ∈ Ico s (time n x) := by
  have dom := d.contains_past hp hx
  obtain ⟨w,hw⟩ := alive _ (d.safe dom)
  obtain ⟨γ,_,_,hγ⟩ := g x dom ht w hw
  obtain ⟨r,⟨hr,hr'⟩,hy,eq⟩ := ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (sub_pos.mpr hs))).and hγ).exists
  exact ⟨γ r,hy,by rw [eq]; constructor <;> linarith⟩

/-- A compact neighborhood of the given past controls the velocities
of both the closest points and the points being tested. -/
structure PastBounds (d : Development P) (p : Space n) where
  hp : p ∈ d.dom
  cp : IsCompact (past P.B d.sol p)
  germ : Germ d
  alive : ∀ u ∈ P.Ω, (P.B u).Nonempty
  L : ℝ
  pos : 0 < L
  r : ℝ
  radius : 0 < r
  K : Set (Space n)
  near : cthickening r (past P.B d.sol p) ∩ world n ⊆ K
  unit : ∀ x ∈ K, ∀ w ∈ P.B (d.sol x), time n w = 1
  bound : ∀ x ∈ K, ∀ w ∈ P.B (d.sol x), ‖w‖ ≤ L
  transfer : ∀ x ∈ K, ∀ y ∈ K, ∀ w ∈ P.B (d.sol x),
    ∃ z ∈ P.B (d.sol y), dist w z ≤ L * dist x y

theorem past_bounds (vel : RegularVelocity P) (d : Development P)
    (alive : ∀ u ∈ P.Ω, (P.B u).Nonempty) (germ : Germ d)
    (hp : p ∈ d.dom) (cp : IsCompact (past P.B d.sol p)) : Nonempty (PastBounds d p) := by
  obtain ⟨r,hr,sub⟩ := cp.exists_cthickening_subset_open d.relative
    (fun _ h => Or.inr (d.contains_past hp h))
  let K := cthickening r (past P.B d.sol p) ∩ world n
  have hc : IsCompact K := cp.cthickening.inter_right
    (isClosed_le continuous_const (time n).continuous)
  have safe : K ⊆ d.dom := fun _ h => omit_neg h.2 (sub h.1)
  obtain ⟨L,hL,bound,transfer⟩ := vel.region d K hc safe
  exact ⟨⟨hp,cp,germ,alive,L,zero_lt_one.trans_le hL,r,hr,K,Subset.rfl,
    fun _ h => vel.time_eq _ (d.safe (safe h)),bound,transfer⟩⟩

namespace PastBounds
variable {d : Development P} (b : PastBounds d p)

theorem inside : past P.B d.sol p ⊆ b.K :=
  fun _ h => b.near ⟨self_subset_cthickening _ h,d.nonneg (d.contains_past b.hp h)⟩

theorem speed : ∀ q ∈ past P.B d.sol p, ∀ w ∈ P.B (d.sol q), ‖w‖ ≤ b.L :=
  fun _ h => b.bound _ (b.inside h)

theorem hit {q : Space n} (hq : q ∈ past P.B d.sol p) (ht : t ∈ Icc 0 (time n p)) :
    ∃ z ∈ past P.B d.sol p, time n z = t ∧ dist q z ≤ b.L * dist (time n q) t := by
  rcases le_total (time n q) t with h|h
  · exact past_advance b.speed hq ⟨h,ht.2⟩
  exact past_retreat b.cp b.speed (b.germ.move b.alive b.hp) hq ⟨ht.1,h⟩

def slice (d : Development P) (p : Space n) (t : ℝ) :=
  past P.B d.sol p ∩ {q | time n q = t}

include b in
theorem slice_compact (t) : IsCompact (slice d p t) :=
  b.cp.inter_right (isClosed_eq (time n).continuous continuous_const)

include b in
theorem slice_nonempty (ht : t ∈ Icc 0 (time n p)) : (slice d p t).Nonempty := by
  obtain ⟨z,hz,eq,_⟩ := b.hit (self_past _ _ p) ht
  exact ⟨z,hz,eq⟩

/-- Outside the time slab the distance is taken to the nearest end
slice. This extension remains Lipschitz for use in convolutions. -/
def stamp (p x : Space n) := max 0 (min (time n x) (time n p))

theorem stamp_id {x : Space n} (ht : time n x ∈ Icc 0 (time n p)) :
    stamp p x = time n x := by simp [stamp,min_eq_left ht.2,max_eq_right ht.1]

include b in
theorem stamp_mem (x : Space n) : stamp p x ∈ Icc 0 (time n p) :=
  ⟨le_max_left _ _,max_le (d.nonneg b.hp) (min_le_right _ _)⟩

theorem stamp_lip (x y : Space n) : dist (stamp p x) (stamp p y) ≤ dist x y := by
  have h : LipschitzWith 1 (time n) := LipschitzWith.of_dist_le_mul
    (fun a b => by simpa only [NNReal.coe_one,one_mul] using dist_le_pi_dist a b none)
  simpa only [NNReal.coe_one,one_mul] using
    (((h.min_const (time n p)).const_max 0).dist_le_mul x y)

def D (d : Development P) (p x : Space n) := infDist x (slice d p (stamp p x))

include b in
theorem closest_ext (x : Space n) : ∃ q ∈ past P.B d.sol p,
    time n q = stamp p x ∧ dist x q = D d p x := by
  obtain ⟨q,⟨hq,tq⟩,eq⟩ := (b.slice_compact _).exists_infDist_eq_dist
    (b.slice_nonempty (b.stamp_mem x)) x
  exact ⟨q,hq,tq,eq.symm⟩

include b in
theorem closest (x : Space n) (ht : time n x ∈ Icc 0 (time n p)) :
    ∃ q ∈ past P.B d.sol p, time n q = time n x ∧ dist x q = D d p x := by
  obtain ⟨q,hq,eq,dist⟩ := b.closest_ext x
  exact ⟨q,hq,eq.trans (stamp_id ht),dist⟩

theorem candidate {x q : Space n} (hq : q ∈ past P.B d.sol p) (eq : time n q = time n x)
    (ht : time n x ∈ Icc 0 (time n p)) : D d p x ≤ dist x q :=
  infDist_le_dist_of_mem (show q ∈ slice d p (stamp p x) from ⟨hq,eq.trans (stamp_id ht).symm⟩)

include b in
theorem zero (q) (hq : q ∈ past P.B d.sol p) : D d p q = 0 := by
  have h := candidate hq rfl ⟨d.nonneg (d.contains_past b.hp hq),past_time (d := d) hq⟩
  exact le_antisymm (h.trans_eq (dist_self _)) infDist_nonneg

theorem nearby {x : Space n} (ht : time n x ∈ Icc 0 (time n p)) (hx : D d p x < b.r) :
    x ∈ b.K := by
  obtain ⟨q,hq,_,eq⟩ := b.closest x ht
  exact b.near ⟨thickening_subset_cthickening _ _
    (mem_thickening_iff.mpr ⟨q,hq,eq.trans_lt hx⟩),ht.1⟩

theorem lip_one (x y : Space n) : D d p x - D d p y ≤ (b.L+1) * dist x y := by
  obtain ⟨q,hq,tq,dy⟩ := b.closest_ext y
  obtain ⟨z,hz,tz,disp⟩ := b.hit hq (b.stamp_mem x)
  rw [tq,dist_comm (stamp p y)] at disp
  have dis := disp.trans (mul_le_mul_of_nonneg_left (stamp_lip (p := p) x y) b.pos.le)
  have cx : D d p x ≤ dist x z :=
    infDist_le_dist_of_mem (show z ∈ slice d p (stamp p x) from ⟨hz,tz⟩)
  linarith only [cx,dist_triangle x y z,dist_triangle y q z,dy,dis]

theorem lip (x y : Space n) : dist (D d p x) (D d p y) ≤ (b.L+1)*dist x y := by
  rw [Real.dist_eq,abs_le]
  have lower := b.lip_one y x
  rw [dist_comm y x] at lower
  exact ⟨by linarith only [lower],b.lip_one x y⟩

include b in
theorem cont : Continuous (D d p) := by
  have h : LipschitzWith ⟨b.L+1,(add_pos b.pos zero_lt_one).le⟩ (D d p) :=
    LipschitzWith.of_dist_le_mul b.lip
  exact h.continuous

private theorem tangent {γ : ℝ → Space n} {q z : Space n} (hγ : γ 0 = q)
    (hv : HasDerivAt γ (-z) 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (q - ε • z) (γ ε) ≤ ε * η := by
  have small := (hasDerivAt_iff_isLittleO.mp hv).def hη
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε h hε
  rw [dist_comm,dist_eq_norm,
    show γ ε - (q - ε • z) = γ ε - q - ε • (-z) by rw [smul_neg]; abel]
  simpa only [hγ,sub_zero,Real.norm_of_nonneg (le_of_lt hε),mul_comm η ε] using h

/-- Follow, backwards, a velocity at the nearest point within L times
the distance of the tested velocity. Concatenation keeps this comparison
curve in the very same past. -/
theorem step (x : Space n) (ht : time n x ∈ Ioc 0 (time n p)) (hx : D d p x < b.r)
    (w : Space n) (hw : w ∈ P.B (d.sol x)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), D d p (x - ε • w) ≤ D d p x + ε * ((b.L+1) * D d p x + η) := by
  have nx := b.nearby (Ioc_subset_Icc_self ht) hx
  obtain ⟨q,hq,tq,dx⟩ := b.closest x (Ioc_subset_Icc_self ht)
  obtain ⟨z,hz,disp⟩ := b.transfer x nx q (b.inside hq) w hw
  have hq' : 0 < time n q := ht.1.trans_eq tq.symm
  obtain ⟨γ,hγ,hv,leg⟩ := b.germ q (d.contains_past b.hp hq) hq' z hz
  filter_upwards [leg,tangent hγ hv hη,Ioc_mem_nhdsGT ht.1] with ε he err hε
  have tx : time n (x - ε • w) = time n x - ε := by
    rw [map_sub,map_smul,b.unit x nx w hw,smul_eq_mul,mul_one]
  have matchTime : time n (γ ε) = time n (x - ε • w) := by rw [he.2,tq,tx]
  have live : time n (x - ε • w) ∈ Icc 0 (time n p) := by
    rw [tx]
    exact ⟨sub_nonneg.mpr hε.2,(sub_le_self _ hε.1.le).trans ht.2⟩
  have hdist := candidate (past_trans b.speed he.1 hq) matchTime live
  have price : dist w z ≤ (b.L+1) * D d p x := by
    rw [← dx]
    exact disp.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  refine hdist.trans ((dist_triangle _ (q - ε • z) _).trans ?_)
  have h := dist_sub_sub_le x (ε • w) q (ε • z)
  rw [dx,dist_smul₀,Real.norm_of_nonneg hε.1.le] at h
  rw [mul_add,← add_assoc]
  exact add_le_add (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left price hε.1.le))) err

def distance : Distance d p where
  D := D d p
  L := b.L+1
  pos := add_pos b.pos zero_lt_one
  r := b.r
  radius := b.radius
  nonneg := fun _ => infDist_nonneg
  cont := b.cont
  zero := b.zero
  closest := b.closest
  lip := fun x _ y _ => b.lip x y
  step := b.step
  unit := fun _ ht hx => b.unit _ (b.nearby ht hx)
  transfer := by
    intro x ht hx y ht' hy w hw
    obtain ⟨z,hz,disp⟩ := b.transfer x (b.nearby ht hx) y (b.nearby ht' hy) w hw
    exact ⟨z,hz,disp.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)⟩

end PastBounds

theorem distance_of_germ (vel : RegularVelocity P)
    (alive : ∀ u ∈ P.Ω, (P.B u).Nonempty) (d : Development P) (germ : Germ d)
    (p : Space n) (hp : p ∈ d.dom) (cp : IsCompact (past P.B d.sol p)) :
    Nonempty (Distance d p) :=
  (past_bounds vel d alive germ hp cp).map PastBounds.distance

/-- Intrinsic velocities and a compact past give a Lipschitz distance
with first-order control in every admissible backward direction. -/
theorem distance_exists {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {Q : Problem n V} {M : V → LocalEnergy.Form V}
    (sys : Branch.Symmetric Q.A Q.D M Q.Ω)
    (intrinsic : ∀ v ∈ Q.Ω, Q.B v = propagation Q M v)
    (d : Development Q) (p : Space n) (hp : p ∈ d.dom) (cp : IsCompact (past Q.B d.sol p)) :
    Nonempty (Distance d p) := by
  obtain ⟨z,hz⟩ := exists_ne (0 : V)
  exact distance_of_germ (intrinsic_regular sys intrinsic)
    (fun v hv => ⟨_,ray_mem M v (intrinsic v hv).symm.subset hz⟩)
    d (past_germ sys intrinsic d) p hp cp

#print axioms distance_exists

end
end Cusp.FullBoundary

