import MHDFourCusp.PressureCollar
import MHDFourCusp.SmallDensity

/-! On a fixed positive-spacing collar, the normal fluxes contain no
inverse label normalization.  At a fixed normalized state the
coefficient J, drift σ, and matrices are unchanged; R, Ri and V shrink.
All three normal fluxes extend continuously to ε=0. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Column Geometric StripNorm Set
open PressureRows (Eigen)
open SmallFrozen (scaleCoeff)
open scoped ContDiff

private abbrev X := ℝ × Q × Q × ℝ

private def geoU (e : Eigen) (p : X) :=
  geometryPair (scaleCoeff p.1 ((symbols e).coeff p.2.1)) (Top.form p.2.1) p.2.2.1

private def topU (e : Eigen) (p : X) :=
  collarPair (scaleCoeff p.1 ((symbols e).coeff p.2.1)) (Top.form p.2.1) p.2.2.1

private def lowU (e : Eigen) (p : X) :=
  lowerCollarPair (scaleCoeff p.1 ((symbols e).coeff p.2.1)) (Top.form p.2.1) p.2.2.2 p.2.2.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem flux_cont {e : Eigen} {p : X}
    (hr : (symbols e).RegularAt p.2.1) (ha : ContDiffAt ℝ 1 Top.form p.2.1)
    (hj : p.2.1.2.1.1 ≠ 0) :
    ContinuousAt (geoU e) p ∧ ContinuousAt (topU e) p ∧ ContinuousAt (lowU e) p := by
  have hp : ContinuousAt (fun q : X => q.2.1) p := by fun_prop
  let c := fun q : X => (symbols e).coeff q.2.1
  have hc := hr.smooth
  have hM : ContinuousAt (fun q => (c q).M) p := hc.M.continuousAt.comp (f := fun q : X => q.2.1) hp
  have hσ : ContinuousAt (fun q => (c q).σ) p := hc.σ.continuousAt.comp (f := fun q : X => q.2.1) hp
  have hR : ContinuousAt (fun q => (c q).R) p := hc.R.continuousAt.comp (f := fun q : X => q.2.1) hp
  have hRi (i : Fin 2) : ContinuousAt (fun q => (c q).Ri i) p := (hc.Ri i).continuousAt.comp (f := fun q : X => q.2.1) hp
  have hV : ContinuousAt (fun q => (c q).V) p := hc.V.continuousAt.comp (f := fun q : X => q.2.1) hp
  have hD (i : Fin 2) : ContinuousAt (fun q => (c q).D i) p := (hc.D i).continuousAt.comp (f := fun q : X => q.2.1) hp
  have hd (i : Fin 2) : ContinuousAt (fun q => (c q).d i) p := (hc.d i).continuousAt.comp (f := fun q : X => q.2.1) hp
  have hJ : ContinuousAt (fun q => (c q).J) p := hc.J.continuousAt.comp (f := fun q : X => q.2.1) hp
  have hA : ContinuousAt (fun q : X => Top.form q.2.1) p := ha.continuousAt.comp (f := fun q : X => q.2.1) hp
  have hj' : (c p).J ≠ 0 := hj
  let a := fun q : X => scaleCoeff q.1 (c q)
  let u := fun q : X => StripNorm.column q.2.2.1
  let A := fun q : X => Top.form q.2.1
  have hAA : ContinuousAt A p := hA
  have eval {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : X → E →L[ℝ] F} {v : X → E}
      (hg : ContinuousAt g p) (hv : ContinuousAt v p) :
      ContinuousAt (fun q => g q (v q)) p :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.continuousAt.comp
      (f := fun q => (g q,v q)) (hg.prodMk hv)
  have form {F H : X → State} (hf : ContinuousAt F p) (hh : ContinuousAt H p) :
      ContinuousAt (fun q => A q (F q) (H q)) p := eval (eval hAA hf) hh
  have sumAt {E : Type} [NormedAddCommGroup E] {f : Fin 2 → X → E}
      (hf : ∀ i, ContinuousAt (f i) p) : ContinuousAt (fun q => ∑ i, f i q) p :=
    tendsto_finset_sum Finset.univ (fun i _ => hf i)
  have hJ' : ContinuousAt (fun q => (a q).J) p := hJ
  have hσ' : ContinuousAt (fun q => (a q).σ) p := hσ
  have hM' : ContinuousAt (fun q => (a q).M) p := hM
  have hD' (i : Fin 2) : ContinuousAt (fun q => (a q).D i) p := hD i
  have hd' (i : Fin 2) : ContinuousAt (fun q => (a q).d i) p := hd i
  have hR' : ContinuousAt (fun q => (a q).R) p := by
    change ContinuousAt (fun q : X => q.1 • (c q).R) p
    fun_prop
  have hV' : ContinuousAt (fun q => (a q).V) p := by
    change ContinuousAt (fun q : X => q.1 • (c q).V) p
    fun_prop
  have hRi' (i : Fin 2) : ContinuousAt (fun q => (a q).Ri i) p := by
    change ContinuousAt (fun q : X => q.1 • (c q).Ri i) p
    fun_prop
  have hJnz : (a p).J ≠ 0 := hj'
  have huj : ContinuousAt (fun q => (u q).j) p := by dsimp [u,StripNorm.column]; fun_prop
  have huk (i : Fin 2) : ContinuousAt (fun q => (u q).k i) p := by dsimp [u,StripNorm.column]; fun_prop
  have huv : ContinuousAt (fun q => (u q).v) p := by dsimp [u,StripNorm.column]; fun_prop
  have huw (i : Fin 2) : ContinuousAt (fun q => (u q).w i) p := by dsimp [u,StripNorm.column]; fun_prop
  have hy (i : Fin 2) : ContinuousAt (fun q => (a q).Y (u q) i) p := by
    unfold Coeff.Y
    fun_prop
  have hz : ContinuousAt (fun q => (a q).Z (u q)) p := by
    simp only [Coeff.Z,Coeff.C_apply]
    exact (eval hM' huv).add (sumAt (fun i => (eval (hD' i) (hy i)).add ((hd' i).smul (hy i))))
  have hx : ContinuousAt (fun q => Xa (a q) (u q)) p := by
    unfold Xa
    fun_prop
  have hb (i : Fin 2) : ContinuousAt (fun q => Corrected.B (a q) (u q) i) p := by
    unfold Corrected.B
    exact (hy i).sub (((huk i).div₀ hJ' hJnz).smul hR')
  have hga : ContinuousAt (fun q => Gₐ (a q) (u q)) p := by
    unfold Gₐ Flux.geometric
    fun_prop
  have hgi (i : Fin 2) : ContinuousAt (fun q => Gᵢ (a q) (u q) i) p := by
    unfold Gᵢ Flux.geometric
    fun_prop
  have hcomp {F H : X → State} (hf : ContinuousAt F p) (hh : ContinuousAt H p) :
      ContinuousAt (fun q => GeoFlux.component (a q) (A q) (F q) (H q) .a) p := by
    simp only [GeoFlux.component,GeoFlux.regular,ContinuousLinearMap.smul_apply,GeoFlux.right_apply]
    exact (hσ'.smul (form hf hf)).add (hJ'.mul (form hh (eval hM' hh)))
  have hgeo : ContinuousAt (fun q => geometryPair (a q) (A q) q.2.2.1) p := by
    change ContinuousAt (fun q => GeoFlux.component (a q) (A q) (Gₐ (a q) (u q)) (Xa (a q) (u q)) .a +
      ∑ i, GeoFlux.component (a q) (A q) (Gᵢ (a q) (u q) i) ((a q).Y (u q) i) .a) p
    exact (hcomp hga hx).add (sumAt fun i => hcomp (hgi i) (hy i))
  have hmatrix {F : X → State} (hf : ContinuousAt F p) :
      ContinuousAt (fun q => ColumnFlux.matrix (a q) (A q) .a (F q) (F q)) p := by
    simp only [ColumnFlux.matrix_normal]
    exact ((hJ'.mul hσ').mul (form hf hf)).add (form hf (eval hM' hf))
  have htop : ContinuousAt (fun q => collarPair (a q) (A q) q.2.2.1) p := by
    change ContinuousAt (fun q => (ColumnFlux.matrix (a q) (A q) .a ((a q).Z (u q)) ((a q).Z (u q)) +
      ∑ i, ColumnFlux.matrix (a q) (A q) .a (Corrected.B (a q) (u q) i) (Corrected.B (a q) (u q) i)) +
      geometryPair (a q) (A q) q.2.2.1) p
    exact ((hmatrix hz).add (sumAt fun i => hmatrix (hb i))).add hgeo
  let V := fun q => (a q).Z (u q) - q.2.2.2 • (a q).M ((a q).Z (u q))
  have hV₀ : ContinuousAt V p := by
    unfold V
    exact hz.sub ((show ContinuousAt (fun q : X => q.2.2.2) p by fun_prop).smul (eval hM' hz))
  have hsum : ContinuousAt (fun q => TransportFlux.square (a q) (u q) (A q)) p := by
    unfold TransportFlux.square
    exact sumAt fun i => form (hy i) (hy i)
  have hlow : ContinuousAt (fun q => lowerPair (a q) (A q) q.2.2.1 q.2.2.2 .a) p := by
    change ContinuousAt (fun q => ((a q).J * (a q).σ * A q (V q) ((a q).Z (u q)) +
      A q (V q) ((a q).M ((a q).Z (u q)))) +
      (a q).J * (a q).σ * TransportFlux.square (a q) (u q) (A q)) p
    exact (((hJ'.mul hσ').mul (form hV₀ hz)).add (form hV₀ (eval hM' hz))).add
      ((hJ'.mul hσ').mul hsum)
  exact ⟨hgeo,htop,hlow.add hgeo⟩

theorem scaled_pairs_bound {e : Eigen} {K : Set Q} {j : ℝ}
    (hc : IsCompact K) (hreg : ∀ z ∈ K, (symbols e).RegularAt z)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 Top.form z) (hj : 0 < j) :
    ∃ P ≥ (0:ℝ), ∀ (ε : ℝ), ε ∈ Icc (0:ℝ) 1 → ∀ z ∈ K, j ≤ z.2.1.1 →
      ∀ h ∈ Icc (-(1/2):ℝ) (1/2), ∀ w : Q,
      |geometryPair (scaleCoeff ε ((symbols e).coeff z)) (Top.form z) w| ≤ P * ‖w‖^2 ∧
      |collarPair (scaleCoeff ε ((symbols e).coeff z)) (Top.form z) w| ≤ P * ‖w‖^2 ∧
      |lowerCollarPair (scaleCoeff ε ((symbols e).coeff z)) (Top.form z) h w| ≤ P * ‖w‖^2 := by
  let L := K ∩ {z : Q | j ≤ z.2.1.1}
  have hL : IsCompact L := hc.inter_right (isClosed_le continuous_const (by fun_prop))
  let T : Set X := Icc (0:ℝ) 1 ×ˢ L ×ˢ Metric.closedBall 0 1 ×ˢ Icc (-(1/2):ℝ) (1/2)
  have hT : IsCompact T := isCompact_Icc.prod (hL.prod ((isCompact_closedBall _ _).prod isCompact_Icc))
  have hs' (p : X) (hp : p ∈ T) := flux_cont (hreg _ hp.2.1.1) (hs _ hp.2.1.1)
    (hj.trans_le hp.2.1.2).ne'
  obtain ⟨A,hA⟩ := hT.exists_bound_of_continuousOn (f := geoU e)
    (fun p hp => (hs' p hp).1.continuousWithinAt)
  obtain ⟨B,hB⟩ := hT.exists_bound_of_continuousOn (f := topU e)
    (fun p hp => (hs' p hp).2.1.continuousWithinAt)
  obtain ⟨C,hC⟩ := hT.exists_bound_of_continuousOn (f := lowU e)
    (fun p hp => (hs' p hp).2.2.continuousWithinAt)
  let P := max 0 (max A (max B C))
  refine ⟨P,le_max_left _ _,fun ε he z hz hJ h hh w => ?_⟩
  let c := scaleCoeff ε ((symbols e).coeff z)
  let S := Top.form z
  refine ⟨quadratic_ball_bound (geometryPair c S) (geometry_pair_smul c S) ?_ w,
    quadratic_ball_bound (collarPair c S) (collarPair_smul c S) ?_ w,
    quadratic_ball_bound (lowerCollarPair c S h) (lowerCollarPair_smul c S h) ?_ w⟩
  · intro v hv
    rw [← Real.norm_eq_abs]
    exact (hA (ε,z,v,h) ⟨he,⟨hz,hJ⟩,hv,hh⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro v hv
    rw [← Real.norm_eq_abs]
    exact (hB (ε,z,v,h) ⟨he,⟨hz,hJ⟩,hv,hh⟩).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · intro v hv
    rw [← Real.norm_eq_abs]
    exact (hC (ε,z,v,h) ⟨he,⟨hz,hJ⟩,hv,hh⟩).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- The controlled coefficient is on the normalized physical state, not
on a compact set which depends on ε. -/
def CollarUnits (e : Eigen) (K : Set Q) (j P : ℝ) : Prop :=
  ∀ {q : PressureRows.Chart} {x : Point} {ε : ℝ}, 0 < ε → ε ≤ 1 →
    q.e = e.scaled ε → Smooth q x → LowerMatrix.normalized ε (state q x) ∈ K →
    j ≤ q.J x → ∀ (cut : ℝ → ℝ) (ν : ℝ),
      |(PressureEnergy.Solution.graph q cut ν).fields.m x| ≤ 1/2 → ∀ α : Word,
      |Geometry.current q α .a x| ≤ P * ‖jet α (state q) x‖^2 ∧
      |(PressureEnergy.Solution.graph q cut ν).current (PressureWord.field q α) .a x| ≤
        P * ‖jet α (state q) x‖^2 ∧
      |Top.current q α .a x| ≤ P * ‖jet α (state q) x‖^2

set_option maxRecDepth 2048 in
theorem collar_uniform_units {e : Eigen} {K : Set Q} {j : ℝ}
    (hc : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 Top.form z) (hj : 0 < j) :
    ∃ P ≥ (0:ℝ), CollarUnits e K j P := by
  obtain ⟨P,hP,hbound⟩ := scaled_pairs_bound hc hr hs hj
  refine ⟨2*P,by positivity,?_⟩
  intro q x ε he he' eq sm hz hj' cut ν hm α
  let z := LowerMatrix.normalized ε (state q x)
  let c := scaleCoeff ε ((symbols e).coeff z)
  let w := jet α (state q) x
  let A := Top.form z
  let m := (PressureEnergy.Solution.graph q cut ν).fields.m x
  have hcoeff : Top.c q x = c := SmallDensity.chart_coeff he.ne' eq (hr z hz)
  have hform : Top.A q x = A := rfl
  have ha := hbound ε ⟨he.le,he'⟩ z hz hj' m (abs_le.mp hm) w
  have hg : Geometry.current q α .a x = geometryPair c A w := by
    rw [← hcoeff,← hform]
    rfl
  have ht : Top.current q α .a x + Geometry.current q α .a x = collarPair c A w := by
    rw [← hcoeff,← hform]
    rfl
  have hl : (PressureEnergy.Solution.graph q cut ν).current (PressureWord.field q α) .a x =
      lowerPair c A w m .a := by
    rw [lower_pair sm,show (symbols q.e).coeff (state q x) = c from hcoeff,
      show Top.form (state q x) = A from hform]
  have hgp : |Geometry.current q α .a x| ≤ P * ‖w‖^2 := by rw [hg]; exact ha.1
  have htop : |Top.current q α .a x + Geometry.current q α .a x| ≤ P * ‖w‖^2 := by rw [ht]; exact ha.2.1
  have hlow : |(PressureEnergy.Solution.graph q cut ν).current (PressureWord.field q α) .a x +
      Geometry.current q α .a x| ≤ P * ‖w‖^2 := by
    rw [hl,hg]
    exact ha.2.2
  have peel {v : ℝ} (hv : |v+Geometry.current q α .a x| ≤ P * ‖w‖^2) :
      |v| ≤ 2*P*‖w‖^2 := by
    have hh := abs_sub (v+Geometry.current q α .a x) (Geometry.current q α .a x)
    rw [add_sub_cancel_right] at hh
    exact hh.trans ((add_le_add hv hgp).trans_eq (by ring))
  exact ⟨hgp.trans (mul_le_mul_of_nonneg_right (by linarith only [hP]) (sq_nonneg _)),
    peel hlow,peel htop⟩

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.collar_uniform_units
