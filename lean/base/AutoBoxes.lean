import ArcCell
import GlobalTube

/-!
# Choosing the two comparison cells

Fix the transverse faces throughout. If the final longitudinal
interval is [-r,r], the initial radius must be r + ν(v-u) on a time
slab [u,v]. We first apply this construction on the later slab. We
then take its initial cell as the final cell of the earlier slab.
-/
namespace Cusp.Reg
open Set LocalEnergy Normal SimpleWave Strip Weights

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R L ν : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → Form E} {F : Fin (n+1) → E → Form E}

set_option maxHeartbeats 1200000 in
/-- Construct a cell backwards from a prescribed final radius. -/
theorem backward_box {u v r gap : ℝ} (ax : Axes e t a y θ l lo up R)
    (dir : Fin (n+1) → κ) (normal : ∀ j, ax.L (Pi.single j 1) = e (dir j))
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (law : ∀ z : E, ∀ d : κ → E, (∑ j, C j z (d (dir j))) =
      A z (d a) + ∑ i, b.D i z (d (y i)))
    (s : System e t dir C B F k N) (hL : s.L ≤ L) (ord : k+sob (n+1) ≤ N)
    (hν : 0 ≤ ν) (speed : s.Speed ax.k ν) (time : u ≤ v) (hr : 0 < r) (hg : 0 < gap) :
    ∃ (box : Region e t (Axes.origin e t) ax.L E k N L) (moving : MovingRegion box ax.k),
      box.start = u ∧ box.stop = v ∧
      box.lo ax.k = -(r+ν*(v-u)) ∧ box.up ax.k = r+ν*(v-u) ∧
      moving.d.left v ax.k = -r ∧ moving.d.right v ax.k = r ∧
      (∀ i, i ≠ ax.k → box.lo i = lo i ∧ box.up i = up i) ∧
      Geometry ax box b A ν ∧ box.dir = dir ∧ box.C = C ∧
      box.sys.W = s.W ∧ box.gap = gap := by
  let o := Axes.origin e t
  let radius := r + ν*(v-u)
  let lower : Point n := fun i => if i = ax.k then -radius else lo i
  let upper : Point n := fun i => if i = ax.k then radius else up i
  have low : lower ax.k = -radius := if_pos rfl
  have high : upper ax.k = radius := if_pos rfl
  have sides (i) (hi : i ≠ ax.k) : lower i = lo i ∧ upper i = up i :=
    ⟨if_neg hi,if_neg hi⟩
  have width (i) : lower i < upper i := by
    by_cases hi : i = ax.k
    · rw [hi,low,high]
      exact neg_lt_self (add_pos_of_pos_of_nonneg hr (mul_nonneg hν (sub_nonneg.mpr time)))
    · rw [(sides i hi).1,(sides i hi).2]
      exact sub_pos.mp (ax.positive.trans_le (ax.fits i))
  have clock (τ : ℝ) (z : Point n) : θ (o τ + ax.L z) = τ := by
    simp [o,Axes.origin,map_smul,ax.time,ax.horizontal]
  have space (τ : ℝ) (z : Point n) : l (o τ + ax.L z) = z ax.k := by
    simp [o,Axes.origin,map_smul,ax.fixed,ax.read]
  have velocity (τ) : HasDerivAt o (e t) τ := by
    simpa only [one_smul] using (hasDerivAt_id' τ).smul_const (e t)
  have left : lower ax.k + ν*(v-u) = -r := by rw [low]; dsimp only [radius]; ring
  have right : upper ax.k - ν*(v-u) = r := by rw [high]; exact add_sub_cancel_right _ _
  have wide : lower ax.k + ν*(v-u) < upper ax.k - ν*(v-u) := by
    rw [left,right]
    exact neg_lt_self hr
  let d : Cone lower upper e t dir o ax.L ax.k u v :=
    ⟨⟨width,normal,velocity⟩,l,θ,space,clock,ax.fixed,ax.time,ν,hν,time,wide⟩
  let box : Region e t o ax.L E k N L :=
    ⟨lower,upper,u,v,gap,hg,time,dir,C,B,F,s,hL,d.cell,ord⟩
  have dl : d.left v ax.k = -r := (if_pos rfl).trans left
  have dr : d.right v ax.k = r := (if_pos rfl).trans right
  exact ⟨box,⟨d,speed⟩,rfl,rfl,low,high,dl,dr,sides,⟨span,law,speed,hν⟩,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 2400000 in
theorem auto_boxes {t₀ Tmax gap₁ gap₂ : ℝ} (ax : Axes e t a y θ l lo up R)
    (dir : Fin (n+1) → κ) (normal : ∀ j, ax.L (Pi.single j 1) = e (dir j))
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (law : ∀ z : E, ∀ d : κ → E, (∑ j, C j z (d (dir j))) =
      A z (d a) + ∑ i, b.D i z (d (y i)))
    (s₁ s₂ : System e t dir C B F k N) (hL₁ : s₁.L ≤ L) (hL₂ : s₂.L ≤ L)
    (ord : k+sob (n+1) ≤ N) (hν : 0 ≤ ν) (speed₁ : s₁.Speed ax.k ν)
    (speed₂ : s₂.Speed ax.k ν) (ht₀ : 0 ≤ t₀) (htmax : t₀ ≤ Tmax)
    (m₁ M₁ m₂ M₂ P D₀ : ℝ) (hgap₁ : 0 < gap₁) (hgap₂ : 0 < gap₂) :
    ∃ (pre aux : Region e t (Axes.origin e t) ax.L E k N L)
      (first : MovingRegion pre ax.k) (second : MovingRegion aux ax.k),
      pre.start = 0 ∧ pre.stop = t₀ ∧ aux.start = t₀ ∧ aux.stop = Tmax ∧
      first.d.left t₀ ≤ aux.lo ∧ aux.up ≤ first.d.right t₀ ∧
      (∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i) ∧
      (∀ i, i ≠ ax.k → aux.up i - aux.lo i = up i - lo i) ∧
      aux.lo ax.k < P-(D₀+ν*pre.stop) ∧ P+(D₀+ν*pre.stop) < aux.up ax.k ∧
      Geometry ax pre b A ν ∧ Geometry ax aux b A ν ∧
      pre.dir = aux.dir ∧ pre.C = aux.C ∧
      BoxContains ax first t₀ m₁ M₁ ∧ BoxContains ax second t₀ m₁ M₁ ∧
      BoxContains ax second Tmax m₂ M₂ ∧
      pre.sys.W = s₁.W ∧ aux.sys.W = s₂.W ∧ pre.gap = gap₁ ∧ aux.gap = gap₂ := by
  let r := max 0 (max (max (-m₁) M₁) (max (max (-m₂) M₂)
    (max (-(P-(D₀+ν*t₀))) (P+(D₀+ν*t₀))))) + 1
  have fit : max 0 (max (max (-m₁) M₁) (max (max (-m₂) M₂)
      (max (-(P-(D₀+ν*t₀))) (P+(D₀+ν*t₀))))) < r := lt_add_one _
  simp only [max_lt_iff] at fit
  obtain ⟨hr,⟨left₁,right₁⟩,⟨left₂,right₂⟩,near,far⟩ := fit
  let r₀ := r + ν*(Tmax-t₀)
  have grow : r ≤ r₀ := le_add_of_nonneg_right (mul_nonneg hν (sub_nonneg.mpr htmax))
  obtain ⟨aux,second,restart,finish,low,high,lastL,lastR,sides₂,geo₂,dir₂,eq₂,W₂,g₂⟩ :=
    backward_box ax dir normal span law s₂ hL₂ ord hν speed₂ htmax hr hgap₂
  obtain ⟨pre,first,start,stop,_,_,atL,atR,sides₁,geo₁,dir₁,eq₁,W₁,g₁⟩ :=
    backward_box ax dir normal span law s₁ hL₁ ord hν speed₁ ht₀ (hr.trans_le grow) hgap₁
  have left : first.d.left t₀ ≤ aux.lo := by
    intro i
    by_cases hi : i = ax.k
    · rw [hi,atL,low]
    · rw [Cone.left,if_neg hi,(sides₁ i hi).1,(sides₂ i hi).1]
  have right : aux.up ≤ first.d.right t₀ := by
    intro i
    by_cases hi : i = ax.k
    · rw [hi,atR,high]
    · rw [Cone.right,if_neg hi,(sides₁ i hi).2,(sides₂ i hi).2]
  have initial : second.d.left t₀ = aux.lo ∧ second.d.right t₀ = aux.up :=
    ⟨(congrArg second.d.left restart.symm).trans second.d.start.1,
      (congrArg second.d.right restart.symm).trans second.d.start.2⟩
  have atStartL : second.d.left t₀ ax.k ≤ m₁ := by
    rw [initial.1,low]
    exact (neg_le_neg grow).trans (neg_le.mp left₁.le)
  have atStartR : M₁ ≤ second.d.right t₀ ax.k := by
    rw [initial.2,high]
    exact right₁.le.trans grow
  have auxSides (i) (hi : i ≠ ax.k) : aux.lo i ≤ lo i ∧ up i ≤ aux.up i :=
    ⟨(sides₂ i hi).1.le,(sides₂ i hi).2.ge⟩
  refine ⟨pre,aux,first,second,start,stop,restart,finish,left,right,
    fun i hi => congrArg₂ (· - ·) (sides₁ i hi).2 (sides₁ i hi).1,
    fun i hi => congrArg₂ (· - ·) (sides₂ i hi).2 (sides₂ i hi).1,?_,?_,
    geo₁,geo₂,dir₁.trans dir₂.symm,eq₁.trans eq₂.symm,?_,
    ⟨atStartL,atStartR,auxSides⟩,?_,W₁,W₂,g₁,g₂⟩
  · rw [low,stop]
    exact (neg_le_neg grow).trans_lt (neg_lt.mp near)
  · rw [high,stop]
    exact far.trans_le grow
  · rw [initial.1] at atStartL
    rw [initial.2] at atStartR
    exact ⟨(left ax.k).trans atStartL,atStartR.trans (right ax.k),
      fun i hi => ⟨(sides₁ i hi).1.le,(sides₁ i hi).2.ge⟩⟩
  · refine ⟨?_,?_,auxSides⟩
    · rw [lastL]
      exact neg_le.mp left₂.le
    · rw [lastR]
      exact right₂.le

end Cusp.Reg
