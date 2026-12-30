import MHDFourCusp.TiltedMovingFace
import MHDFourCusp.TiltedMovingFlat

/-!
# Physical periodicity of the attached pressure chart

The maximizing trials need not be periodic as a choice. Equality of
the charts in the physical past allows both translates to be read in
one trial. The full differential then has the same period on the open
set. Passing to the one-sided limits preserves these identities.
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X)
open PressureRows (Chart)
open CartesianEnergy (perturbedProblem)
open History (speed)
open Roof (below open_slab closedStrip since place incoming inset terminal attach)
open scoped ContDiff

namespace CenteredPencil
variable {ε t₀ κ : ℝ} {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    {a b : Strip.Point 2} {q₀ : Chart} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}
    (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

theorem joint_turn (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (j : Fin 2) :
    let d := (Pi.single j (2*Real.pi) : Angles)
    Function.Periodic T d ∧
    ∀ v ∈ below T (a 0) (b 0), h.joint (v+(0,d,0)) = h.joint v := by
  intro d
  have per : Function.Periodic T d := by
    have eq : d = (2*Real.pi) • (Pi.single j 1 : Angles) := by
      funext k
      by_cases hk : k = j <;> simp [d,Pi.single_apply,hk]
    rw [eq]
    exact h.supports.periodic j
  have phase (k) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = d k := by
    by_cases hk : k = j
    · exact ⟨1,by simp [d,hk]⟩
    · exact ⟨0,by simp [d,Pi.single_apply,hk]⟩
  refine ⟨per,?_⟩
  rintro ⟨s,z,l⟩ hv
  have live : (s,z+d,l) ∈ below T (a 0) (b 0) :=
    ⟨hv.1,show s < T (z+d) by rw [per]; exact hv.2.1,hv.2.2⟩
  have one : speed κ (h.p z) d = 1 := by
    simpa [speed,FullCover.rate,FullCover.qCos,FullCover.dot] using
      speed_at_shift (κ := κ) phase (h.p z) 0
  have late : s < T z*speed κ (h.p z) (z+d-z) := by
    rw [show z+d-z = d by abel,one,mul_one]
    exact hv.2.1
  have sum : ((s,z,l) : X)+(0,d,0) = (s,z+d,l) := by simp
  have same := Lifted.lift_period (t₀ := t₀) (Lifted.pair_periodic u (h.periodic z)) phase (s,z,l)
  rw [sum] at same ⊢
  exact (h.joint_eq lo up z live late).trans same

include h in
private theorem attach_turn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {d : Angles} (per : Function.Periodic T d)
    (move : ∀ v ∈ below T (a 0) (b 0), f (v+(0,d,0)) = f v)
    (v : X) (hv : v ∈ closedStrip (a 0) (b 0) (T 0/4)) :
    attach T f (v.1,v.2.1+d,v.2.2) = attach T f v := by
  rcases v with ⟨s,z,l⟩
  have eq (r) (hr : r ∈ Ico (-(T 0/4)) 0) :
      f (inset T r (z+d,l)) = f (inset T r (z,l)) := by
    have hm := move _ (Roof.inset_mem h.floor hr hv.2)
    rw [Roof.inset_eq] at hm
    rw [Roof.inset_eq,Roof.inset_eq]
    simpa [per z] using hm
  simp only [attach,place]
  by_cases nt : s < 0
  · rw [if_pos nt,if_pos nt]
    exact eq s ⟨hv.1.1.le,nt⟩
  rw [if_neg nt,if_neg nt]
  unfold terminal limUnder
  apply congrArg lim
  apply Filter.map_congr
  have pos := div_pos (h.duration 0).1 (by norm_num : (0:ℝ) < 4)
  filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr pos)] with r hr
  exact eq r hr

theorem chart_turn (lo : ∀ j : Fin 2, a j.succ = 0)
    (up : ∀ j : Fin 2, b j.succ = 2*Real.pi) (g : Continuous T)
    (v : X) (hv : v ∈ closedStrip (a 0) (b 0) (T 0/4)) (j : Fin 2) :
    let v' := (v.1,v.2.1+Pi.single j (2*Real.pi),v.2.2)
    attach T h.position v' = attach T h.position v ∧
    attach T h.field v' = attach T h.field v ∧
    attach T (fderiv ℝ h.field) v' = attach T (fderiv ℝ h.field) v := by
  let d := (Pi.single j (2*Real.pi) : Angles)
  obtain ⟨per,move⟩ := h.joint_turn lo up j
  have op : IsOpen (below T (a 0) (b 0)) :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst (g.comp continuous_snd.fst)).inter
        ((open_slab _ _).preimage continuous_snd))
  have field (x) (hx : x ∈ below T (a 0) (b 0)) : h.field (x+(0,d,0)) = h.field x :=
    congrArg Prod.snd (move x hx)
  refine ⟨h.attach_turn (f := h.position) per (fun x hx => congrArg Prod.fst (move x hx)) v hv,
    h.attach_turn per field v hv,h.attach_turn (f := fderiv ℝ h.field) per ?_ v hv⟩
  intro x hx
  rw [← fderiv_comp_add_right ((0,d,0) : X)]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [op.mem_nhds hx] with y hy
  exact field y hy
end CenteredPencil

theorem Budget.attach_identity (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b →
      ∀ τ r' : ℝ, τ ≤ T 0/4 → r' ≤ r →
      let W := Roof.closedStrip (-r') r' τ
      let Φ := Roof.attach T h.position
      let F := Roof.attach T h.field
      let G := Roof.attach T (fderiv ℝ h.field)
      (∃ C : ℝ, ∀ y ∈ W, q₀.e.ℓ (F y).1 = y.2.2 + C) ∧
      (∀ j : Fin 2, Function.Periodic h.label (Pi.single j (2*Real.pi))) ∧
      ∀ y ∈ W, ∀ j : Fin 2, let y' := (y.1,y.2.1+Pi.single j (2*Real.pi),y.2.2)
        Φ y' = Φ y ∧ F y' = F y ∧ G y' = G y := by
  filter_upwards [w.bulk i hk,w.final_spacing i hk] with ε body shape
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src τ r' short narrow W Φ F G
  have sub : W ⊆ closedStrip (a 0) (b 0) (T 0 / 4) := by
    intro y hy
    rw [left,right]
    exact ⟨⟨(neg_le_neg short).trans_lt hy.1.1,hy.1.2⟩,
      (neg_le_neg narrow).trans_lt hy.2.1,hy.2.2.trans_le narrow⟩
  obtain ⟨_,g,_,_,_,_,C,read⟩ := body h started hr left right lo up src
  have turn := h.chart_turn lo up g.continuous
  refine ⟨⟨C,?_⟩,?_,fun y hy => turn y (sub hy)⟩
  · intro y hy
    have invert : since T (place T y) = y := by simp [place,since,Roof.inset_eq]
    have hm : place T y ∈ Roof.past T (a 0) (b 0) (T 0/4) := by
      change since T (place T y) ∈ closedStrip (a 0) (b 0) (T 0/4)
      rw [invert]
      exact sub hy
    have idn := (read _ hm).2.2.2.1
    rw [Roof.incoming,Function.comp_apply,invert] at idn
    simpa only [F,place,Roof.inset_eq] using idn
  · intro j z
    have hh := Ioo_subset_Icc_self (h.label_inside z)
    have eq := (shape h started hr left right src z (h.label z) hh).2.2.mpr rfl
    have pos := div_pos (h.duration 0).1 (by norm_num : (0:ℝ) < 4)
    have here : (0,z,h.label z) ∈ closedStrip (a 0) (b 0) (T 0 / 4) :=
      ⟨⟨neg_lt_zero.mpr pos,le_rfl⟩,h.label_inside z⟩
    have same : terminal T h.field (z+Pi.single j (2*Real.pi),h.label z) =
        terminal T h.field (z,h.label z) := by
      simpa only [attach,lt_self_iff_false,if_false] using (turn _ here j).2.1
    symm
    apply (shape h started hr left right src _ (h.label z) hh).2.2.mp
    rw [same]
    exact eq

#print axioms CenteredPencil.joint_turn
#print axioms CenteredPencil.chart_turn
#print axioms Budget.attach_identity
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
