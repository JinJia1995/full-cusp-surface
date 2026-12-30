import MHDFourCusp.TiltedAffineColumn
import MHDFourCusp.PressureCell

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology
open PressureRows (Chart D Axis dy db)
open Divergence (dt)
open PressureEnergy (Dir Col Flux Box totalDiv)
open scoped ContDiff

/-- The actual affine pullback of the native column current. Only the
time component mixes with the transverse components. -/
def affineColumnCurrent (q : Chart) (H : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) : Flux
  | .t => fun x => columnCurrent q H .t (affineClock t d₀ g x) -
      ∑ i : Axis, (t x * D (dy i) g x) * columnCurrent q H (.y i) (affineClock t d₀ g x)
  | .a => fun x => g x * columnCurrent q H .a (affineClock t d₀ g x)
  | .y i => fun x => g x * columnCurrent q H (.y i) (affineClock t d₀ g x)

theorem affineColumnCurrent_regular (q : Chart) (H : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (b : Box)
    (hg : b.On (fun x => ContDiffAt ℝ 2 g x))
    (hf : b.On (fun x => ∀ j, ContDiffAt ℝ 1 (columnCurrent q H j) (affineClock t d₀ g x)))
    (ht : ∀ i, t (b.shift i) = 0)
    (hgp : ∀ i, Function.Periodic g (b.shift i))
    (hfp : ∀ i, Function.Periodic (columnCurrent q H (.y i)) (b.shift i)) :
    b.RegularFlux (affineColumnCurrent q H t d₀ g) := by
  constructor
  · intro s hs z hz j
    let x := PressureEnergy.event s z
    have hG := hg s hs z hz
    have hG₁ : ContDiffAt ℝ 1 g x := hG.of_le (by decide)
    have hC : ContDiffAt ℝ 1 (affineClock t d₀ g) x := by
      have htC : ContDiffAt ℝ 1 (fun y => t y) x := t.contDiff.contDiffAt
      unfold affineClock PressureRows.clockChange
      exact (contDiffAt_id.add ((htC.mul (hG₁.sub contDiffAt_const)).smul contDiffAt_const)).add contDiffAt_const
    have hF (k : Dir) : ContDiffAt ℝ 1
        (fun y => columnCurrent q H k (affineClock t d₀ g y)) x :=
      (hf s hs z hz k).comp x hC
    cases j with
    | t =>
      apply (hF .t).sub
      apply ContDiffAt.sum
      intro i _
      have hd : ContDiffAt ℝ 1 (fun y => D (dy i) g y) x := by
        unfold D
        have hd' : ContDiffAt ℝ 1 (fderiv ℝ g) x :=
          hG.fderiv_right (by decide)
        exact hd'.clm_apply contDiffAt_const
      exact (t.contDiff.contDiffAt.mul hd).mul (hF (.y i))
    | a => exact hG₁.mul (hF .a)
    | y i => exact hG₁.mul (hF (.y i))
  · intro i x
    have hC : affineClock t d₀ g (x + b.shift i) =
        affineClock t d₀ g x + b.shift i := by
      simp only [affineClock, PressureRows.clockChange, map_add, ht i, add_zero, hgp i x]
      abel
    change g (x + b.shift i) * columnCurrent q H (.y i)
        (affineClock t d₀ g (x + b.shift i)) =
      g x * columnCurrent q H (.y i) (affineClock t d₀ g x)
    rw [hC, hgp i x, hfp i]

/-- The same Piola identity in the divergence notation used by cell integration. -/
theorem affineColumnCurrent_div (q : Chart) (H : Point → Col)
    (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ) (x : Point)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ y in 𝓝 x, D dt g y = 0) (hgb : D db g x = 0)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hH : (base q).Smooth H (affineClock t d₀ g x)) :
    totalDiv (affineColumnCurrent q H t d₀ g) x =
      g x * totalDiv (columnCurrent q H) (affineClock t d₀ g x) := by
  let p := affineClock t d₀ g x
  have hd := actual_entrance_clock_divergence t db d₀ g x (columnCurrent q H .t)
    (columnCurrent q H .a) (fun i => columnCurrent q H (.y i)) ht hb hy
    hg h0 hgb (columnCurrent_diff q H p h hH .t)
    (columnCurrent_diff q H p h hH .a) (fun i => columnCurrent_diff q H p h hH (.y i))
  simpa only [totalDiv, PressureEnergy.spaceDiv, PressureEnergy.diagonal,
    PressureEnergy.vec, dt, db, dy, Divergence.dx, D, affineColumnCurrent, add_assoc] using hd

private theorem periodic_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {v : Point} (hf : Function.Periodic f v) :
    Function.Periodic (fderiv ℝ f) v := by
  intro x
  rw [← fderiv_comp_add_right v, funext hf]

private theorem periodic_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {v : Point} (hf : Function.Periodic f v) (α : Word) :
    Function.Periodic (jet α f) v := by
  induction α generalizing f with
  | nil => exact hf
  | cons j β ih =>
    rw [jet_cons]
    apply ih
    intro x
    change fderiv ℝ f (x + v) (Cartesian.e j) = fderiv ℝ f x (Cartesian.e j)
    rw [periodic_fderiv hf x]

private theorem shift_clock (t : Point →L[ℝ] ℝ) (g : Point → ℝ) (v x : Point)
    (ht : t v = 0) (hg : Function.Periodic g v) :
    PressureRows.clockChange t dt g (x + v) = PressureRows.clockChange t dt g x + v := by
  simp only [PressureRows.clockChange, map_add, ht, add_zero, hg x]
  abel

theorem entranceWordColumn_periodic (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (α : Word) (v : Point)
    (ht : t v = 0) (hg : Function.Periodic g v)
    (hq : Function.Periodic (state q) v) :
    Function.Periodic (entranceWordColumn q t d₀ g α) v := by
  have hp : Function.Periodic (state q ∘ affineClock t d₀ g) v := by
    intro x
    have hC : affineClock t d₀ g (x+v) = affineClock t d₀ g x + v := by
      unfold affineClock
      rw [shift_clock t g v x ht hg]
      abel
    exact (congrArg (state q) hC).trans (hq _)
  intro x
  have he : x + v - d₀ = x - d₀ + v := by abel
  have hgi : Function.Periodic (fun u => (g u)⁻¹) v :=
    fun z => congrArg Inv.inv (hg z)
  unfold entranceWordColumn
  rw [he, shift_clock t _ v _ ht hgi, periodic_jet hp α]

theorem columnCurrent_periodic (q : Chart) (H : Point → Col) (v : Point)
    (hd : Function.Periodic q.data v) (hH : Function.Periodic H v) (j : Dir) :
    Function.Periodic (columnCurrent q H j) v := by
  have hU : Function.Periodic q.U v := fun x => congrArg PressureRows.Data.U (hd x)
  have hc : Function.Periodic (c q) v := fun x =>
    congrArg (PressureEnergy.coeff ∘ q.e.frame) (hd x)
  intro x
  have hc' : (base q).c (x+v) = (base q).c x := hc x
  simp only [columnCurrent, PressureEnergy.Graph.Z, matrix, A, hc x, hc', hH x, hU x]

private theorem periodic_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {v : Point} (hf : Function.Periodic f v) (a : Point) :
    Function.Periodic (D a f) v :=
  fun x => congrArg (fun L : Point →L[ℝ] E => L a) (periodic_fderiv hf x)

theorem chart_data_periodic (q : Chart) (b : Box) (i : Fin 2)
    (hΦ : Function.Periodic q.Φ (b.shift i))
    (hu : Function.Periodic q.u (b.shift i)) :
    Function.Periodic q.data (b.shift i) := by
  have hU : Function.Periodic q.U (b.shift i) := by
    intro x
    have he : q.graph (x + b.shift i) = q.graph x + b.shift i := by
      rw [PressureRows.Chart.graph, PressureRows.Chart.graph, hΦ x, map_add,
        show PressureRows.label (b.shift i) = 0 from b.shift_label i, add_zero, add_right_comm]
    exact (congrArg q.u he).trans (hu _)
  intro x
  have hJ : q.J (x + b.shift i) = q.J x := periodic_D hΦ db x
  have hK (j : Axis) : q.K j (x + b.shift i) = q.K j x := periodic_D hΦ (dy j) x
  have hW (j : Axis) : q.W j (x + b.shift i) = q.W j x := periodic_D hU (dy j) x
  simp only [PressureRows.Chart.data, PressureRows.Chart.V, PressureRows.Chart.args,
    hJ, hK, hW, hU x, periodic_D hU db x]

theorem columnCurrent_C1 (q : Chart) (H : Point → Col) (x : Point)
    (h : PressureWord.Smooth q x) (hH : PressureEnergy.Graph.ColumnC1 H x)
    (j : Dir) : ContDiffAt ℝ 1 (columnCurrent q H j) x := by
  have hR : ContDiffAt ℝ 1 (fun y => (q.frame y).R) x :=
    (h.vector.comp x (h.U.prodMk (contDiffAt_pi.mpr fun i =>
      step_smooth h.graph (sideIndex i)))).of_le (by simp)
  have hB (i : Axis) : ContDiffAt ℝ 1 (fun y => Corrected.B (c q y) (H y) i) x :=
    (h.frame.Y hH i).sub ((hH.k i).div h.frame.J h.valid.positive.ne' |>.smul hR)
  have hM := h.matrix_reg j
  have hZ := h.frame.Z hH
  exact ((hM.clm_apply hZ).clm_apply hZ).add (ContDiffAt.sum (s := Finset.univ)
    (f := fun i y => matrix q j y (Corrected.B (c q y) (H y) i)
      (Corrected.B (c q y) (H y) i))
    (fun i _ => (hM.clm_apply (hB i)).clm_apply (hB i)))

theorem entranceWordColumn_C1_of_jet (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (α : Word) (x : Point)
    (h : ContDiffAt ℝ ∞ (jet α (state q ∘ affineClock t d₀ g) ∘
      (fun z => PressureRows.clockChange t dt (fun u => (g u)⁻¹) (z - d₀))) x) :
    PressureEnergy.Graph.ColumnC1 (entranceWordColumn q t d₀ g α) x := by
  have h₁ := h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  exact ⟨h₁.snd.fst.fst, fun i => contDiffAt_pi.mp h₁.snd.fst.snd i,
    h₁.snd.snd.fst, fun i => contDiffAt_pi.mp h₁.snd.snd.snd i⟩

theorem entranceWordColumn_C1 (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (α : Word) (x : Point)
    (ht : t dt = 1) (hn : g x ≠ 0) (hi : g (PressureRows.clockChange t dt g x) = g x)
    (hg : ContDiffAt ℝ ∞ g x) (hg' : ContDiffAt ℝ ∞ g (PressureRows.clockChange t dt g x))
    (hq : PressureWord.Smooth q (affineClock t d₀ g x)) :
    PressureEnergy.Graph.ColumnC1 (entranceWordColumn q t d₀ g α)
      (affineClock t d₀ g x) := by
  let p := affineClock t d₀ g x
  let K := fun z => PressureRows.clockChange t dt (fun u => (g u)⁻¹) (z-d₀)
  have he : K p = x := by
    dsimp only [K,p,affineClock]
    rw [add_sub_cancel_right]
    exact PressureRows.clock_inverse_at t dt g x ht hn hi
  have htC (z : Point) : ContDiffAt ℝ ∞ (fun y => t y) z := t.contDiff.contDiffAt
  have hF : ContDiffAt ℝ ∞ (affineClock t d₀ g) x := by
    unfold affineClock PressureRows.clockChange
    exact (contDiffAt_id.add ((htC x |>.mul (hg.sub contDiffAt_const)).smul
      contDiffAt_const)).add contDiffAt_const
  have hj := jet_smooth (hq.packed.comp x hF) α
  have hK₀ : ContDiffAt ℝ ∞ (fun z => PressureRows.clockChange t dt
      (fun u => (g u)⁻¹) z) (PressureRows.clockChange t dt g x) := by
    have hgi := hg'.inv (show g (PressureRows.clockChange t dt g x) ≠ 0 by rw [hi]; exact hn)
    exact contDiffAt_id.add (((htC _).mul (hgi.sub contDiffAt_const)).smul contDiffAt_const)
  have hd : p - d₀ = PressureRows.clockChange t dt g x := by
    dsimp only [p,affineClock]
    rw [add_sub_cancel_right]
  have hK₁ : ContDiffAt ℝ ∞ (fun z => PressureRows.clockChange t dt
      (fun u => (g u)⁻¹) z) (p-d₀) := by rw [hd]; exact hK₀
  have hK : ContDiffAt ℝ ∞ K p := hK₁.comp p (contDiffAt_id.sub contDiffAt_const)
  have hj' : ContDiffAt ℝ ∞ (jet α (state q ∘ affineClock t d₀ g)) (K p) := by
    rw [he]
    exact hj
  exact entranceWordColumn_C1_of_jet q t d₀ g α p (hj'.comp p hK)

theorem entranceWordCurrent_regular (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (α : Word) (b : Box)
    (hg : b.On (fun x => ContDiffAt ℝ 2 g x))
    (hf : b.On (fun x => ∀ j, ContDiffAt ℝ 1
      (columnCurrent q (entranceWordColumn q t d₀ g α) j) (affineClock t d₀ g x)))
    (ht : ∀ i, t (b.shift i) = 0)
    (hgp : ∀ i, Function.Periodic g (b.shift i))
    (hΦ : ∀ i, Function.Periodic q.Φ (b.shift i))
    (hu : ∀ i, Function.Periodic q.u (b.shift i)) :
    b.RegularFlux (affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g) := by
  refine affineColumnCurrent_regular q _ t d₀ g b hg hf ht hgp (fun i => ?_)
  have hd := chart_data_periodic q b i (hΦ i) (hu i)
  have hs : Function.Periodic (state q) (b.shift i) :=
    fun x => congrArg pack (hd x)
  exact columnCurrent_periodic q _ _ hd
    (entranceWordColumn_periodic q t d₀ g α _ (ht i) (hgp i) hs) (.y i)

/-- Fixed-cut balance on precisely the same differentiated MHD column.
The identity specifying the source holds only on the cut, not globally. -/
theorem entranceWordCell_rate (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (α : Word) (b : Box) (s : ℝ) (r : Point → ℝ)
    (hs : s ∈ Ico b.start b.stop)
    (hf : b.RegularFlux (affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g))
    (hr : ∀ z ∈ Icc b.lo b.hi,
      totalDiv (affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g)
        (PressureEnergy.event s z) = r (PressureEnergy.event s z)) :
    let F := affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g
    HasDerivWithinAt (b.mass (F .t)) (b.mass r s + b.collar F s) (Ici s) s := by
  let F := affineColumnCurrent q (entranceWordColumn q t d₀ g α) t d₀ g
  have he : b.mass (totalDiv F) s = b.mass r s := by
    unfold Box.mass
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro z hz
    exact congrArg (b.weight z * ·) (hr z hz)
  rw [← he]
  exact hf.rate hs

/-- No smooth-current or periodic-current assumption is needed on the
actual cell: physical periodicity and the two smooth coordinate maps
supply them. The full native divergence is kept before estimating any
part of the signed source or the collar flux. -/
theorem entranceWordCell_native_rate (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point)
    (g : Point → ℝ) (α : Word) (b : Box) (s : ℝ)
    (hs : s ∈ Ico b.start b.stop)
    (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hshift : ∀ i, t (b.shift i) = 0)
    (hgp : ∀ i, Function.Periodic g (b.shift i))
    (hΦ : ∀ i, Function.Periodic q.Φ (b.shift i))
    (hu : ∀ i, Function.Periodic q.u (b.shift i))
    (hg : b.On (fun x => ContDiffAt ℝ ∞ g x))
    (hgi : b.On (fun x => ContDiffAt ℝ ∞ g (PressureRows.clockChange t dt g x)))
    (hn : b.On (fun x => g x ≠ 0))
    (hi : b.On (fun x => g (PressureRows.clockChange t dt g x) = g x))
    (h0 : b.On (fun x => ∀ᶠ y in 𝓝 x, D dt g y = 0))
    (hgb : b.On (fun x => D db g x = 0))
    (hq : b.On (fun x => PressureWord.Smooth q (affineClock t d₀ g x))) :
    let H := entranceWordColumn q t d₀ g α
    let F := affineColumnCurrent q H t d₀ g
    HasDerivWithinAt (b.mass (F .t))
      (b.mass (fun x => g x * totalDiv (columnCurrent q H) (affineClock t d₀ g x)) s +
        b.collar F s) (Ici s) s := by
  let H := entranceWordColumn q t d₀ g α
  have hC : b.On (fun x => PressureEnergy.Graph.ColumnC1 H (affineClock t d₀ g x)) :=
    fun a ha z hz => entranceWordColumn_C1 q t d₀ g α _ ht (hn a ha z hz) (hi a ha z hz)
      (hg a ha z hz) (hgi a ha z hz) (hq a ha z hz)
  have hg₂ : b.On (fun x => ContDiffAt ℝ 2 g x) :=
    fun a ha z hz => (hg a ha z hz).of_le (by decide)
  have hf := entranceWordCurrent_regular q t d₀ g α b hg₂
    (fun a ha z hz j => columnCurrent_C1 q H _ (hq a ha z hz) (hC a ha z hz) j)
    hshift hgp hΦ hu
  apply entranceWordCell_rate q t d₀ g α b s _ hs hf
  intro z hz
  have hsc := Ico_subset_Icc_self hs
  have h := hq s hsc z hz
  exact affineColumnCurrent_div q H t d₀ g _ ht hb hy (hg₂ s hsc z hz)
    (h0 s hsc z hz) (hgb s hsc z hz) h (h.frame.smooth (hC s hsc z hz))

end MHDFourCusp.MHD.PressureWord.Top

#print axioms MHDFourCusp.MHD.PressureWord.Top.affineColumnCurrent_div
#print axioms MHDFourCusp.MHD.PressureWord.Top.entranceWordColumn_periodic
#print axioms MHDFourCusp.MHD.PressureWord.Top.entranceWordColumn_C1
#print axioms MHDFourCusp.MHD.PressureWord.Top.entranceWordCell_native_rate
