import MHDFourCusp.CollarJetAlgebra
import MHDFourCusp.CollarChartAmplitude
import MHDFourCusp.PressureSmoothPacked

/-! On a fixed exterior collar, one additional ordinary Cartesian
derivative suffices for all pressure-state words. Normalizing the
physical field cancels the inverse amplitude before taking derivatives. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Set Filter Topology
open PressureRows (Chart Eigen Args D db dy label)
open scoped ContDiff Topology

def physicalPacked (q : Chart) (x : Point) : Q :=
  (q.u x,((q.normalLabel x)⁻¹,fun i => q.graphSlope (dy i) x),
    D db q.u x-q.normalLabel x • q.e.vector (q.u x,fun i => q.graphSlope (dy i) x),
    fun i => D (dy i) q.u x+q.graphSlope (dy i) x • D db q.u x)

theorem physicalPacked_germ {q : Chart} {z : Point} (h : Smooth q z) :
    state q =ᶠ[𝓝 z] physicalPacked q ∘ q.graph := by
  filter_upwards [h.valid_germ] with y hy
  exact congrArg pack (Chart.data_pullback hy)

variable {S : Type} {g : S → Chart} {z : S → Point} {ε : S → ℝ}
  {e : Eigen} {K : Set Args} {N : ℕ}

set_option maxHeartbeats 1600000 in
theorem exterior_pressure_words_with_floor
    {d : ℝ} (hd : 0 < d)
    (hK : IsCompact K) (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (ha : ∀ p, ε p ∈ Ioc (0:ℝ) 1)
    (hE : ∀ p, (g p).e = e.scaled (ε p))
    (hS : ∀ p, Smooth (g p) (z p))
    (harg : ∀ p, (g p).args (z p) ∈ K)
    (hj : ∀ p, d ≤ (g p).normalLabel ((g p).graph (z p)))
    (hF : SmoothJetBound (fun p => (g p).graph (z p)) (N+1)
      (fun p => Chart.normalizedState (ε p) (g p).u)) :
    ∃ C ≥ (0:ℝ), ∀ α : Word, α.length ≤ N → ∀ p, ‖jet α (state (g p)) (z p)‖ ≤ C := by
  let x := fun p => (g p).graph (z p)
  let F := fun p => Chart.normalizedState (ε p) (g p).u
  let A := fun p y => (g p).normalLabel y
  let Kf := fun p y i => (g p).graphSlope (dy i) y
  have near (p : S) : ∀ᶠ y in 𝓝 (x p), DifferentiableAt ℝ (g p).u y :=
    (((hS p).physical.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ hy => hy.differentiableAt le_rfl
  have hA : SmoothJetBound x N A := ((hF.diff (some 0)).linear e.ℓ).germ (fun p =>
    (near p).mono fun y hy => Chart.normalLabel_scaled (hE p) hy)
  obtain ⟨M₁,hM₁,hAt⟩ := hA.2 [] (by simp)
  have hr (p : S) : A p (x p) ∈ Icc d M₁ := by
    have h₁ : d ≤ A p (x p) := hj p
    have h₂ : ‖A p (x p)‖ ≤ M₁ := hAt p
    rw [Real.norm_eq_abs,abs_of_nonneg (hd.le.trans h₁)] at h₂
    exact ⟨h₁,h₂⟩
  have hInv : SmoothJetBound x N (fun p y => (A p y)⁻¹) :=
    hA.inv hd hr
  have hSlope (i : Index) :
      SmoothJetBound x N (fun p => (g p).graphSlope (Cartesian.e i)) := by
    let a := Cartesian.e i
    have hNum : SmoothJetBound x N (fun p y => label a-e.ℓ (D a (F p) y)) :=
      (SmoothJetBound.const (label a)).sub ((hF.diff i).linear e.ℓ)
    apply (hInv.smul hNum).germ
    intro p
    filter_upwards [near p] with y hy
    rw [Chart.graphSlope_scaled (hE p) hy,smul_eq_mul,div_eq_mul_inv,
      ← Chart.normalLabel_scaled (hE p) hy,mul_comm]
  have hKf : SmoothJetBound x N Kf :=
    SmoothJetBound.pi (fun i => hSlope (some i.succ))
  have hAmp : SmoothJetBound x N (fun p _ => ε p) :=
    SmoothJetBound.const_family ⟨1,zero_le_one,fun p => by
      rw [Real.norm_eq_abs,abs_of_pos (ha p).1]; exact (ha p).2⟩
  have hU : SmoothJetBound x N (fun p => (g p).u) := by
    apply ((SmoothJetBound.const MHD.rest).add (hAmp.smul hF.reduce)).germ
    intro p
    filter_upwards [] with y
    change (g p).u y = MHD.rest+ε p • ((ε p)⁻¹ • ((g p).u y-MHD.rest))
    rw [smul_inv_smul₀ (ha p).1.ne',add_sub_cancel]
  have hDU (i : Index) : SmoothJetBound x N (fun p y => D (Cartesian.e i) (g p).u y) :=
    (hAmp.smul (hF.diff i)).germ (fun p =>
      (near p).mono fun y hy => Chart.physical_normalized_deriv (ha p).1.ne' hy _)
  have hArgs : SmoothJetBound x N (fun p y => ((g p).u y,Kf p y)) := hU.prod hKf
  have hArgEq (p : S) : ((g p).u (x p), Kf p (x p)) = (g p).args (z p) := by
    change ((g p).U (z p),Kf p (x p)) = (g p).args (z p)
    congr 1
    funext i
    change (g p).graphSlope (dy i) ((g p).graph (z p)) = (g p).K i (z p)
    rw [Chart.graphSlope_eq (hS p).valid,PressureRows.label_y,sub_zero]
    rfl
  have hRight : SmoothJetBound x N (fun p y => e.vector ((g p).u y,Kf p y)) :=
    hArgs.comp hK (fun p => by rw [hArgEq p]; exact harg p) he
  have hRight' : SmoothJetBound x N (fun p y => (g p).e.vector ((g p).u y,Kf p y)) := by
    apply (hAmp.smul hRight).germ
    intro p
    filter_upwards [] with y
    rw [hE p] <;> rfl
  have hV := (hDU (some 0)).sub (hA.smul hRight')
  have hW := SmoothJetBound.pi (fun i : Fin 2 =>
    (hDU (some i.succ)).add ((hSlope (some i.succ)).smul (hDU (some 0))))
  have hPacked : SmoothJetBound x N (fun p => physicalPacked (g p)) :=
    hU.prod ((hInv.prod hKf).prod (hV.prod hW))
  have all (α : Word) (hα : α.length ≤ N) : Bound (fun p => jet α (state (g p)) (z p)) := by
    apply (pullWord_bound g hSlope hPacked α hα).congr
    intro p
    rw [← Chart.pullWord_eq (hS p).valid_germ (hS p).physical (hPacked.1 p),
      (jet_congr (physicalPacked_germ (hS p)) α).self_of_nhds]
  exact uniform_words (fun _ α _ hα => all α hα)

set_option maxHeartbeats 1600000 in
theorem exterior_pressure_words
    (hK : IsCompact K) (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (ha : ∀ p, ε p ∈ Ioc (0:ℝ) 1)
    (hE : ∀ p, (g p).e = e.scaled (ε p))
    (hS : ∀ p, Smooth (g p) (z p))
    (harg : ∀ p, (g p).args (z p) ∈ K)
    (hj : ∀ p, (g p).J (z p) ≤ 1)
    (hF : SmoothJetBound (fun p => (g p).graph (z p)) (N+1)
      (fun p => Chart.normalizedState (ε p) (g p).u)) :
    ∃ C ≥ (0:ℝ), ∀ α : Word, α.length ≤ N → ∀ p, ‖jet α (state (g p)) (z p)‖ ≤ C := by
  apply exterior_pressure_words_with_floor (by norm_num : 0 < (1:ℝ)) hK he ha hE hS harg _ hF
  intro p
  rw [Chart.normalLabel_inv (hS p).valid]
  simpa using (inv_le_inv₀ (show 0 < (1:ℝ) by norm_num) (hS p).valid.positive).mpr (hj p)

theorem uniform_exterior_pressure {e : Eigen} {K : Set Args}
    (hK : IsCompact K) (he : ∀ w ∈ K, ContDiffAt ℝ ∞ e.vector w)
    (M : ℝ) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (g : Chart) (z : Point) (ε : ℝ), ε ∈ Ioc 0 1 →
      g.e = e.scaled ε → Smooth g z → g.args z ∈ K → g.J z ≤ 1 →
      (∀ α : Word, α.length ≤ N+1 →
        ‖jet α (Chart.normalizedState ε g.u) (g.graph z)‖ ≤ M) →
      ∀ α : Word, α.length ≤ N → ‖jet α (state g) z‖ ≤ C := by
  let S := {p : Chart × Point × ℝ // p.2.2 ∈ Ioc (0:ℝ) 1 ∧
    p.1.e = e.scaled p.2.2 ∧ Smooth p.1 p.2.1 ∧ p.1.args p.2.1 ∈ K ∧
    p.1.J p.2.1 ≤ 1 ∧ ∀ α : Word, α.length ≤ N+1 →
      ‖jet α (Chart.normalizedState p.2.2 p.1.u) (p.1.graph p.2.1)‖ ≤ M}
  let G : S → Chart := fun p => p.1.1
  let z : S → Point := fun p => p.1.2.1
  let ε : S → ℝ := fun p => p.1.2.2
  have hF : SmoothJetBound (fun p => (G p).graph (z p)) (N+1)
      (fun p => Chart.normalizedState (ε p) (G p).u) :=
    ⟨fun p => contDiffAt_const.smul (p.2.2.2.1.physical.sub contDiffAt_const),
      fun α hα => ⟨max 0 M,le_max_left _ _,fun p => (p.2.2.2.2.2.2 α hα).trans (le_max_right _ _)⟩⟩
  obtain ⟨C,hC,h⟩ := exterior_pressure_words hK he (fun p : S => p.2.1)
    (fun p => p.2.2.1) (fun p => p.2.2.2.1) (fun p => p.2.2.2.2.1)
    (fun p => p.2.2.2.2.2.1) hF
  exact ⟨C,hC,fun g z ε ha hE hS hk hj hF α hα => h α hα ⟨(g,z,ε),ha,hE,hS,hk,hj,hF⟩⟩

end MHDFourCusp.MHD.PressureWord.Ordinary
end
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.exterior_pressure_words
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.uniform_exterior_pressure
