import StrongPassage
import ClassicalLifespan

/-!
# Classical comparison for a development given by its spatial jets

An approximating field is smooth at every point of a live slice.
To apply the spatial embedding we extend this single trace by keeping
its time coordinate fixed. All spatial derivatives on the slice are
unchanged. The resulting gradient bound passes to the limit with one
constant on the whole time interval, even as time decreases to zero.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory SimpleWave StripNorm Chain
open scoped ContDiff Topology

variable {n k N : ℕ} {R K c P D₀ T : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E]

theorem jet_slice_extension [NormedSpace ℝ E] (hr : 0 < R) (hp : ∀ i, 0 < period i)
    {Y : Space n → E} {t : ℝ}
    (per : ∀ i, Function.Periodic Y ((axes hr period hp).period i))
    (smooth : ∀ x, time n x = t → ContDiffAt ℝ ∞ Y x) :
    ∃ V : Space n → E, ContDiff ℝ ∞ V ∧
      (∀ i, Function.Periodic V ((axes hr period hp).period i)) ∧
      ∀ α : List (Index n), none ∉ α → ∀ x, time n x = t → mixed e α V x = mixed e α Y x := by
  let Q := fun x : Space n => x + (t-time n x) • e none
  have hQ : ContDiff ℝ ∞ Q :=
    contDiff_id.add ((contDiff_const.sub (time n).contDiff).smul contDiff_const)
  have clock (x) : time n (Q x) = t := by
    simp only [Q,map_add,map_smul,(axes hr period hp).time,smul_eq_mul,mul_one,add_sub_cancel]
  have hv : ContDiff ℝ ∞ (Y ∘ Q) :=
    contDiff_iff_contDiffAt.mpr fun x => (smooth (Q x) (clock x)).comp x hQ.contDiffAt
  have same (x) (hx : time n x = t) : (Y ∘ Q) x = Y x := by
    simp only [Function.comp_apply,Q,hx,sub_self,zero_smul,add_zero]
  refine ⟨Y ∘ Q,hv,?_,slice_trace_words (axes hr period hp) same smooth
    (fun _ _ => hv.contDiffAt)⟩
  intro j x
  simp only [Function.comp_apply,Q,map_add,((axes hr period hp).common_period j).1,add_zero]
  rw [add_right_comm]
  exact per j _

variable [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {Ω H : Set E}
  {pre aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N K}
  {J : List (Index n) → Lp E 2 (Cell.cellVolume pre.lo pre.up)} {U : Space n → E}

set_option maxHeartbeats 2200000 in
theorem jet_gradient [CompleteSpace E] (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (prof : Branch.Profile A f w x₀ Ω) (hc : 0 < c)
    (dev : JetDevelopment (axes hr period hp) pre aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c P D₀ J T U)
    (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 ≤ b) (hT : b < T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, time n x ∈ Ioc 0 b → |longitudinal n x| ≤ a →
      ∀ j : Fin (n+1), ‖fderiv ℝ U x (e (some j))‖ ≤ L := by
  rcases hb.eq_or_lt with h | _
  · subst b
    exact ⟨0,le_rfl,fun _ hx => (not_le.mpr hx.1 hx.2).elim⟩
  obtain ⟨_,_,_,_,_,Tᵢ,Y,lim,app,sol,_⟩ := dev
  obtain ⟨r,gap,lt⟩ := exists_between hT
  have live : ∀ᶠ i in atTop, r < Tᵢ i := lim.eventually (lt_mem_nhds lt)
  obtain ⟨M,bound⟩ := app.bound (c*(r-b)) (mul_pos hc (sub_pos.mpr gap))
  obtain ⟨L,hL,estimate⟩ := slab_uniform hr hp prof a ha M
  refine ⟨L,hL,?_⟩
  intro x hx inside j
  have ht : time n x ∈ Ioo 0 T := ⟨hx.1,hx.2.trans_lt hT⟩
  have conv := sol.jets x ht (fun _ => x) tendsto_const_nhds (e (some j))
  apply le_of_tendsto conv.norm
  filter_upwards [live] with i hi
  have here : time n x ∈ Ico 0 (Tᵢ i) := ⟨hx.1.le,hx.2.trans_lt (gap.trans hi)⟩
  have dist : r-b ≤ Tᵢ i-time n x := sub_le_sub hi.le hx.2
  obtain ⟨V,sm,per,words⟩ := jet_slice_extension hr hp (t := time n x) (app.per i)
    (fun z hz => app.smooth i z (hz.symm ▸ here))
  have slice := (bound i _ here (mul_le_mul_of_nonneg_left dist hc.le)).of_words words
  have point := (estimate V sm per H x inside slice).2 [some j] (by simp) (by simp)
  rw [words [some j] (by simp) x rfl] at point
  exact point

variable [FiniteDimensional ℝ E] {B : E → LocalEnergy.Form E} {p : Normal.Symbols (Fin n) E}

set_option maxHeartbeats 2800000 in
theorem jet_lifespan (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (sys : Branch.Symmetric A p.D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    (law : aux.Compatible (some 0) (fun i : Fin n => some i.succ) p A)
    (compact : IsCompact H) (safe : H ⊆ Ω) (hc : 0 < c)
    (dev : JetDevelopment (axes hr period hp) pre aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c P D₀ J T U) :
    ClassicalLifespan period A p.D Ω T U := by
  have gradient := jet_gradient hr hp prof hc dev
  obtain ⟨_,_,_,_,_,_,_,lim,app,sol,_,_,_,_,_,_,hs,lt,path⟩ := dev
  have states := sol.stays app (axes_span hr period hp) compact hc lim
  have flow : ClassicalFlow period A p.D Ω T U := by
    intro b hb
    refine ⟨H,compact,safe,⟨?_,fun x hx => states x ⟨hx.1,hx.2.trans_lt hb.2⟩,?_,?_,?_⟩⟩
    · intro i
      rw [← axes_period hr period hp i]
      exact sol.per i
    · intro x hx
      exact (sol.continuous x ⟨hx.1,hx.2.trans_lt hb.2⟩).mono (fun _ hy => hy.1)
    · intro x hx
      have here : time n x ∈ Ioo 0 T := ⟨hx.1,hx.2.trans_lt hb.2⟩
      exact ⟨sol.regular x here,(law.equation (sol.phys x here).2).self_of_nhds⟩
    · intro a ha
      obtain ⟨L,hL,grad⟩ := gradient a ha b hb.1 hb.2
      refine ⟨L,hL,?_⟩
      intro t ht z hz j
      apply grad _ _ _ j
      · simpa [time,Axes.origin,e] using ht
      · have h : |z 0| ≤ a := abs_le.mpr ⟨hz.1 0,hz.2 0⟩
        simpa [longitudinal,Axes.origin,e] using h
  exact flow.lifespan sys hs lt path

end Cusp.Cartesian
