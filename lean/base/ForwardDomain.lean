import ConeStrip
import PlaneCell

/-!
# A forward domain of dependence through a physical point

We translate each transverse interval to center it on the point and
keep its full period. The longitudinal radius at the initial time is
the distance traveled at speed ν plus η. The extra radius permits a
positive time interval even when the point lies on the initial slice.
-/
namespace Cusp.Reg
open Set Strip SimpleWave LocalEnergy

variable {ι κ E : Type} {D : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {lo up : Point n} {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {σ : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}
  {R ν s b : ℝ} {u v : D → E}

set_option maxHeartbeats 2000000 in
theorem forward_domain (ax : Axes e t a y θ l lo up R)
    (sys : System e t σ C B F 0 0)
    (columns : ∀ j, ax.L (Pi.single j 1) = e (σ j))
    (speed : sys.Speed ax.k ν) (hν : 0 ≤ ν)
    (span : ∀ z, ∃ w, z = Axes.origin e t (θ z) + ax.L w)
    (pu : ∀ i, Function.Periodic u (ax.period i))
    (pv : ∀ i, Function.Periodic v (ax.period i))
    (h : s < b) (x : D) (hx : θ x ∈ Icc s b) (η : ℝ) (pos : 0 < η)
    (hu : ∀ z, θ z ∈ Icc s b → |l z-l x| ≤ ν*(θ x-s)+η →
      u z ∈ sys.W ∧ Solves e t σ C u z)
    (hv : ∀ z, θ z ∈ Icc s b → |l z-l x| ≤ ν*(θ x-s)+η →
      v z ∈ sys.W ∧ Solves e t σ C v z) :
    ∃ p : ConeDomain κ n u v, p.contains x ∧ ∀ z ∈ Icc p.lo p.up,
      let x₀ := p.o p.a + p.L z
      θ x₀ = s ∧ |l x₀-l x| ≤ ν*(θ x-s)+η := by
  obtain ⟨w,hw⟩ := span x
  let o := Axes.origin e t
  have clock (τ : ℝ) (z : Point n) : θ (o τ + ax.L z) = τ := by
    simp [o,Axes.origin,map_smul,ax.time,ax.horizontal]
  have space (τ : ℝ) (z : Point n) : l (o τ + ax.L z) = z ax.k := by
    simp [o,Axes.origin,map_smul,ax.fixed,ax.read]
  have key : l x = w ax.k := (congrArg l hw).trans (space (θ x) w)
  let δ := η/(1+ν)
  have hδ : 0 < δ := div_pos pos (by positivity)
  let finish := min b (θ x + δ)
  have dur : s < finish := lt_min h (hx.1.trans_lt (lt_add_of_pos_right _ hδ))
  have last : θ x ≤ finish := le_min hx.2 (le_add_of_nonneg_right hδ.le)
  have cost : ν*(finish-s) < ν*(θ x-s)+η := by
    have he : δ*(1+ν) = η := div_mul_cancel₀ _ (by positivity)
    have hle : finish ≤ θ x + δ := min_le_right _ _
    linarith only [hδ,he,mul_le_mul_of_nonneg_left hle hν]
  let r : Point n := fun i =>
    if i = ax.k then ν*(θ x-s)+η else (up i-lo i)/2
  have radius : r ax.k = ν*(θ x-s)+η := if_pos rfl
  have positive (i) : 0 < r i := by
    by_cases hi : i = ax.k
    · rw [hi,radius]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hν (sub_nonneg.mpr hx.1)) pos
    · rw [show r i = (up i-lo i)/2 from if_neg hi]
      exact half_pos (ax.positive.trans_le (ax.fits i))
  have width (i) : (w-r) i < (w+r) i :=
    (sub_lt_self (w i) (positive i)).trans (lt_add_of_pos_right _ (positive i))
  have time (τ) : HasDerivAt o (e t) τ := by
    simpa only [one_smul] using (hasDerivAt_id' τ).smul_const (e t)
  have wide : (w-r) ax.k + ν*(finish-s) < (w+r) ax.k - ν*(finish-s) := by
    rw [Pi.sub_apply,Pi.add_apply,radius]
    linarith only [cost]
  let d : Cone (w-r) (w+r) e t σ o ax.L ax.k s finish :=
    ⟨⟨width,columns,time⟩,l,θ,space,clock,ax.fixed,ax.time,ν,hν,dur.le,wide⟩
  have directions (j) (hj : j ≠ t) : ∃ z, ax.L z = e j := by
    rcases ax.dirs j hj with rfl | ⟨i,rfl⟩
    · exact ⟨_,ax.normal⟩
    · exact ⟨_,ax.transverse i⟩
  have sides : Cone.Transverse (w-r) (w+r) o ax.L ax.k s finish v u := by
    intro τ _ j hj z z' pair
    obtain ⟨i,rfl⟩ := (ax.full j).resolve_left hj
    have size : (w+r) (ax.j i) - (w-r) (ax.j i) = up (ax.j i) - lo (ax.j i) := by
      simp only [Pi.add_apply,Pi.sub_apply,r,if_neg hj]
      ring
    have shift : liftCell (w-r) (w+r) o ax.L τ z' - liftCell (w-r) (w+r) o ax.L τ z =
        ax.period i := by
      unfold StripNorm.cellPair at pair
      rw [liftCell,liftCell,pair,size,map_add,map_smul,add_sub_add_left_eq_sub,
        add_sub_cancel_left]
      rfl
    exact shift.symm ▸ And.intro (pv i) (pu i)
  have close (τ : ℝ) (z : Point n) (hz : z ∈ Icc (w-r) (w+r)) :
      |l (o τ + ax.L z) - l x| ≤ ν*(θ x-s)+η := by
    rw [space,key,← radius,abs_le]
    have left : w ax.k - r ax.k ≤ z ax.k := hz.1 ax.k
    have right : z ax.k ≤ w ax.k + r ax.k := hz.2 ax.k
    constructor <;> linarith only [left,right]
  have phys (τ) (hτ : τ ∈ Icc s finish) (z : Point n) (hz : z ∈ Icc (d.left τ) (d.right τ)) :
      let q := o τ + ax.L z
      v q ∈ sys.W ∧ u q ∈ sys.W ∧ Solves e t σ C v q ∧ Solves e t σ C u q ∧
        ∀ p, |F ax.k (v q) p p| ≤ ν * B (v q) p p := by
    have ht : θ (o τ + ax.L z) ∈ Icc s b := by
      rw [clock]
      exact ⟨hτ.1,hτ.2.trans (min_le_left _ _)⟩
    have room := close τ z (Icc_subset_Icc (d.outer hτ.1).1 (d.outer hτ.1).2 hz)
    obtain ⟨wu,su⟩ := hu _ ht room
    obtain ⟨wv,sv⟩ := hv _ ht room
    exact ⟨wv,wu,sv,su,speed _ wv⟩
  let p : ConeDomain κ n u v := ⟨e,t,σ,ax.k,o,ax.L,w-r,w+r,s,finish,dur,C,B,F,sys,d,
    directions,sides,phys⟩
  refine ⟨p,⟨θ x,⟨hx.1,last⟩,w,?_,hw⟩,?_⟩
  · have center : w ∈ Icc (w-r) (w+r) :=
      ⟨fun i => sub_le_self _ (positive i).le,fun i => le_add_of_nonneg_right (positive i).le⟩
    apply (d.inside center).mpr
    change (w ax.k-r ax.k) + ν*(θ x-s) ≤ w ax.k ∧ w ax.k ≤ (w ax.k+r ax.k) - ν*(θ x-s)
    rw [radius]
    constructor <;> linarith only [pos]
  · exact fun z hz => ⟨clock s z,close s z hz⟩

end Cusp.Reg
