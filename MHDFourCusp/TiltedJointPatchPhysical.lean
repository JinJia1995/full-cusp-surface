import MHDFourCusp.TiltedJointPatchWalls
import MHDFourCusp.TiltedBufferedPressurePatch

/-!
# The buffered physical restart supplies periodic patches

All hypotheses about the physical band, graph heights, energy and
pressure pencil are on the old cut. The positive-time closed bracket,
its wall separation, and its actual smooth pressure inverses are obtained
at one common time scale from the finite-energy restart theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Set Filter FullBoundary
open PressureRows (Chart db label)
open PressureRows.Chart (atLong)
open PressureEnergy (Box)
open PressureWord.Ordinary.CoreTrace (clockMap clockMap_event)
open PressureWord.Top (Cell)
open Terminal.EntranceCell (Radius branch physical physical_germ physical_periodic)
open Terminal.EntranceCell.Compression.Tilted
  (Lapse atlas sectionPoint position Represents gap_of_wider patch_of_buffer)
open scoped ContDiff Topology

variable {B : Box} {g : Divergence.Point → ℝ}

private theorem line_clock (hg : Lapse B g)
    (hn : ∀ p (h : ℝ), g (p+h • db) = g p) (s : ℝ) (z : Space) :
    g (PressureEnergy.event 0 z) = g (event s (normalPoint 0 (fun j => z j.succ))) := by
  let y := fun j : Fin 2 => z j.succ
  have hz : normalPoint (z 0) y = z := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [← hg.fixed s z]
  change g (event s z) = _
  exact (congrArg (fun w => g (event s w)) hz.symm).trans
    ((congrArg g (section_event_normal_shift s (z 0) y)).trans (hn _ _))

private theorem fibre_label (B : Box) (g : Divergence.Point → ℝ) (s : ℝ) (z : Space) :
    label (sectionPoint B g s z) = z 0 := PressureWord.LowerMatrix.label _ _

private theorem atLong_section (hg : Lapse B g)
    (hn : ∀ p (h : ℝ), g (p+h • db) = g p) (s u : ℝ) (z : Space) (a : ℝ) :
    let y := fun j : Fin 2 => z j.succ
    let k := g (event s (normalPoint 0 y))
    atLong (sectionPoint B g u z) a = event (B.start+u*k) (normalPoint a y) := by
  intro y k
  have hz : normalPoint (z 0) y = z := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [atLong,fibre_label,sectionPoint,line_clock hg hn s z]
  let t := B.start+u*k
  change event t z+(a-z 0) • db = event t (normalPoint a y)
  have hh := section_event_normal_shift t (z 0) y
  rw [hz] at hh
  rw [hh,section_event_normal_shift t a y,add_assoc,← add_smul,add_sub_cancel]

private theorem old_sample (hg : Lapse B g)
    (hn : ∀ p (h : ℝ), g (p+h • db) = g p) (s : ℝ) (z : Space) (a : ℝ) :
    atLong (sectionPoint B g s z) a =
      clockMap B.start g (event s (normalPoint a (fun j => z j.succ))) := by
  rw [atLong_section hg hn s,clockMap_event]
  rw [section_event_normal_shift s a,hn]

/-- The old core section may have more labels than the cell of the atlas.
Only the latter is used for the new stage. The physical field in the
atlas is the usual periodic representative of this development. -/
theorem buffered_cut_atlas_patch :
    ∃ ρ > (0:ℝ), StrictTraceBall ρ ∧
    ∀ {I : Type} {ε : ℝ} {ξ : PressureEnergy.Space → State}
      (u : Development (MHD.CartesianEnergy.perturbedProblem ε ξ)) (hu : Greatest u)
      (B : Box) (c a b d H₀ D₀ δ l r W m M : ℝ)
      (ha : 0 < a) (hab : a < b) (hd : 0 < d)
      (hH₀ : 0 ≤ H₀) (hD₀ : 0 ≤ D₀) (hδ : 0 < δ)
      (hm : 0 < m) (hM : 0 < M) (hband : Icc (c-b) (c+b) ⊆ Icc (l-W) (r+W))
      (R T : I → Space → ℝ) (shape : LocalCutShape R T c a d)
      (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
        ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) α (R i) x‖ ≤ H₀)
      (G : BufferedCoreSection u B R l r W ρ D₀ m M)
      (n : ℕ) (μ ε₀ : G.CentralLabel → ℝ) (E : ℝ) (energy : OldCoreEnergy G.coreGeometry n μ ε₀ E)
      (j : Family) (κ H L U : ℝ) (hSpec : Radius j κ H) (he : 0 < ε),
      ∃ τ > 0, ∀ (i : I) (b : Box) (q : Chart) (f : Divergence.Scalar) (c₀ L₀ U₀ : ℝ)
        (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (hg : Lapse B (G.g i)),
        G.a i = B.start → 0 ≤ G.s i → G.q i = position q f →
        q.e = branch j ε → q.u = MHDFourCusp.Terminal.EntranceCell.physical u →
        (atlas q u.dom u.sol c₀ sub hg).Runs f (G.s i) →
        Icc L₀ U₀ ⊆ Icc (B.lo 0) (B.hi 0) →
        L₀ ≤ b.lo 0-δ → b.hi 0+δ ≤ U₀ →
        (∀ y : FullAtlas.Y 2, (∀ k, y k ∈ Icc 0 (2*Real.pi)) →
          let p := fun v => clockMap (G.a i) (G.g i) (event (G.s i) (normalPoint v y))
          let F := fun v => (G.q i).Φ (p v)
          (∀ v ∈ Icc L₀ U₀, (G.q i).e.ℓ ((G.q i).U (p v)) = v+c₀ ∧
            dist ((G.q i).U (p v)) rest ≤ κ ∧ ‖fun j => (G.q i).K j (p v)‖ ≤ κ) ∧
          ∀ x ∈ Icc (F L₀) (F U₀), l+W < x ∧ x < r-W ∧ x ∈ Ioo L U ∧
            T i (normalPoint x y)-R i (normalPoint x y) = d) →
        (atlas q u.dom u.sol c₀ sub hg).Patch f (G.s i) (G.s i+τ) := by
  obtain ⟨ρ,hρ,hBall,restart⟩ := buffered_cut_pressure_fibre
  refine ⟨ρ,hρ,hBall,?_⟩
  intro I ε ξ u hu B c a b d H₀ D₀ δ l r W m M ha hab hd hH₀ hD₀ hδ hm hM hband
    R T shape heightWords G n μ ε₀ E energy j κ H L U hSpec he
  obtain ⟨τ,hτ,obtainFibre⟩ := restart u hu B c a b d H₀ D₀ δ 2 l r W m M ha hab hd
    hH₀ hD₀ hδ (by norm_num) hm hM hband R T shape heightWords G n μ ε₀ E energy j κ H L U hSpec he
  refine ⟨τ,hτ,?_⟩
  intro i box q f c₀ L₀ U₀ sub hg ha₀ hs hq heq hphys old hRange hL hU hroom
  let y := fun z : Cell box => fun j : Fin 2 => z.val j.succ
  let p := fun (z : Cell box) (v : ℝ) =>
    clockMap (G.a i) (G.g i) (event (G.s i) (normalPoint v (y z)))
  have hy (z : Cell box) (k : Fin 2) : y z k ∈ Icc 0 (2*Real.pi) := by
    have hz := sub z.property
    rw [← G.boxLo k,← G.boxHi k]
    exact ⟨hz.1 k.succ,hz.2 k.succ⟩
  have sample (z : Cell box) (v : ℝ) :
      atLong (sectionPoint B (G.g i) (G.s i) z) v = p z v := by
    unfold p
    rw [ha₀]
    exact old_sample hg (G.gNormal i) _ _ _
  have llt : L₀ < box.lo 0 := hL.trans_lt (sub_lt_self _ hδ)
  have ult : box.hi 0 < U₀ := (lt_add_of_pos_right _ hδ).trans_le hU
  have lr : L₀ < U₀ := (llt.trans_le (box.sides 0)).trans ult
  have per (k : Fin 2) : Function.Periodic q.u (B.shift k) := by
    rw [hphys,Box.shift,G.boxHi,G.boxLo,sub_zero]
    exact physical_periodic u k
  refine patch_of_buffer hs (le_add_of_nonneg_right hτ.le) old per (gap_of_wider llt ult) ?_ ?_
  · intro z v hv
    let Z : Cell B := ⟨normalPoint v (y z),
      ⟨fun k => Fin.cases (hRange hv).1 (fun k => (G.boxLo k).symm ▸ (hy z k).1) k,
       fun k => Fin.cases (hRange hv).2 (fun k => (G.boxHi k).symm ▸ (hy z k).2) k⟩⟩
    have smooth : PressureWord.Smooth (G.q i) (p z v) := G.chart i Z
    rw [sample,← hq]
    refine ⟨smooth,?_,(G.reaches i Z).1,(G.reaches i Z).2.2⟩
    obtain ⟨c',hc'⟩ := smooth.valid.coordinate
    have val : label (p z v) = v := by rw [← sample,PressureRows.Chart.atLong_label]
    have atx := hc'.self_of_nhds
    rw [val] at atx
    have eq : c' = c₀ := add_left_cancel (atx.symm.trans ((hroom (y z) (hy z)).1 v hv).1)
    exact eq ▸ hc'
  · intro w hw z
    let s := G.s i
    let k := G.g i (event s (normalPoint 0 (y z)))
    have hk : k ∈ Ioc 0 2 := by
      have e : G.g i (PressureEnergy.event 0 z) = k := line_clock hg (G.gNormal i) s z
      rw [← e]
      exact hg.size _ (sub z.property)
    have inc : w-s ∈ Ioc 0 τ := ⟨sub_pos.mpr hw.1,by
      have hu : w ≤ s+τ := hw.2
      linarith only [hu]⟩
    have hv : z.val 0+c₀ ∈ Icc (box.lo 0+c₀) (box.hi 0+c₀) :=
      ⟨add_le_add_right (z.property.1 0) _,add_le_add_right (z.property.2 0) _⟩
    obtain ⟨core,plateau⟩ := hroom (y z) (hy z)
    have be : (G.q i).e = branch j ε := by rw [hq]; exact heq
    have h := obtainFibre i (y z) (hy z) L₀ U₀ (box.lo 0+c₀) (box.hi 0+c₀) c₀
      be hk.1 hk.2 lr hRange (by linarith only [hL]) (by linarith only [hU]) core plateau
      (w-s) inc (z.val 0+c₀) hv
    have fibre : PressureFibre u.dom u.sol q.e c₀ (f (p z L₀)) (f (p z U₀))
        (label (sectionPoint B (G.g i) w z)+c₀) (atLong (sectionPoint B (G.g i) w z))
        (sectionPoint B (G.g i) w z) := by
      let t := B.start+w*k
      have ray : atLong (sectionPoint B (G.g i) w z) = fun a => event t (normalPoint a (y z)) :=
        funext (fun a => atLong_section hg (G.gNormal i) s w z a)
      have center : sectionPoint B (G.g i) w z = event t (normalPoint (z.val 0) (y z)) := by
        have h₀ := congrFun ray (label (sectionPoint B (G.g i) w z))
        simpa only [atLong,sub_self,zero_smul,add_zero,fibre_label] using h₀
      dsimp only at h
      have pos : (G.q i).Φ = f := by rw [hq]; rfl
      have time : G.a i+(G.s i+(w-s))*k = t := by
        rw [ha₀,show G.s i+(w-s) = w from add_sub_cancel _ _]
      rw [pos,time,add_sub_cancel_right,← heq] at h
      rw [ray,fibre_label,center]
      exact h
    dsimp only
    rw [sample,sample]
    refine ⟨?_,fibre.lower,fibre.upper,fibre.roots,?_⟩
    · intro x hx
      obtain ⟨inside,ht,smooth⟩ := fibre.live x hx
      exact ⟨inside,by rw [hphys]; exact physical_germ u inside ht,smooth.continuousAt⟩
    · intro x hx he'
      obtain ⟨φ,_,smooth,eq⟩ := fibre.charts x hx he'
      exact ⟨φ,smooth,eq⟩

end MHDFourCusp.MHD.GraphVector
end
#print axioms MHDFourCusp.MHD.GraphVector.buffered_cut_atlas_patch
