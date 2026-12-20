import FullCuspSolve
import FullCuspUniform

/-!
# Smooth approximation on the original time slices

Two maximal classical flows with the same almost-everywhere trace have
the same lifespan and agree up to that time. We use this on the flat
slices. In particular the approximating sequence obtained in Cartesian
coordinates works for the solution selected by the family of cuts.
-/
namespace Cusp.Cartesian
open Set Filter MeasureTheory Entry SimpleWave StripNorm Chain Weights
open scoped ContDiff Topology

variable {n N : ℕ} {R : ℝ} {period : Fin n → ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω H : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

variable {k : ℕ} {L P D₀ c T : ℝ} {hr : 0 < R} {hp : ∀ i, 0 < period i}
  {pre aux : Reg.Region e none (Axes.origin e none) (spatial n) E k N L}
  {p : Normal.Symbols (Fin n) E} {U : Space n → E}

/-- The same sequence as in `StrongApproximation`, with values in the
physical state domain on each approximant's entire lifespan. -/
def PhysicalApproximation (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)
    (A : E → E →L[ℝ] E) (D : Fin n → E → E →L[ℝ] E) (f : ℝ → E) (N : ℕ)
    (P D₀ T : ℝ) (U : Space n → E) (Ω : Set E) : Prop :=
  ∃ (Tᵢ : ℕ → ℝ) (W : ℕ → Space n → E),
    (∀ i, 0 < Tᵢ i) ∧ Tendsto Tᵢ atTop (𝓝 T) ∧
    (∀ i j, Function.Periodic (W i) ((axes hr period hp).period j)) ∧
    (∀ i x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → W i x = f (longitudinal n x)) ∧
    (∀ i x, time n x ∈ Ico 0 (Tᵢ i) → W i x ∈ Ω) ∧
    (∀ i x, time n x ∈ Ico 0 (Tᵢ i) → ContDiffAt ℝ ∞ (W i) x ∧ equation A D (W i) x) ∧
    (∀ x, time n x ∈ Ico 0 T → Tendsto (fun i => W i x) atTop (𝓝 (U x))) ∧
    ∀ b ∈ Ico 0 T,
      CylinderCauchy hr period hp (N-1) W b ∧
      SobolevSlab period N U W b ∧
      ∃ a : ℝ, 0 < a ∧ ∀ x, time n x ∈ Icc 0 b → a < |longitudinal n x| →
        U x = f (longitudinal n x) ∧ ∀ i, b < Tᵢ i → W i x = U x

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 4600000 in
theorem physical_development (sys : Branch.Symmetric A p.D B Ω) (prof : Branch.Profile A f w x₀ Ω)
    (law : aux.Compatible (some 0) (fun i : Fin n => some i.succ) p A)
    (compact : IsCompact H) (safe : H ⊆ Ω) (hc : 0 < c) (hN : 2*sob (n+1)+2 ≤ N)
    (widths : ∀ i : Fin n, pre.up i.succ-pre.lo i.succ = period i)
    (left : pre.lo 0 < P-D₀) (right : P+D₀ < pre.up 0)
    {J : List (Index n) → Lp E 2 (Cell.cellVolume pre.lo pre.up)}
    (dev : ClassicalDevelopment (axes hr period hp) pre aux (cylinderVolume hr period hp)
      (f ∘ longitudinal n) H c P D₀ J T U) :
    PhysicalApproximation hr period hp A p.D f N P D₀ T U Ω := by
  obtain ⟨u,sm,out,per,jets,Tᵢ,W,lim,app,sol,_⟩ := dev
  have side (i : Fin (n+1)) (hi : i ≠ 0) :
      pre.up i-pre.lo i = upper R period i-lower R i := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ j => simpa only [upper,lower,Fin.cases_succ,sub_zero] using widths j
  have all := strong_prefix sys prof law compact safe hc hN pre side left right sm out per
    J jets app lim sol.values
  refine ⟨Tᵢ,W,app.pos,lim,app.per,?_,?_,?_,sol.values,?_⟩
  · exact fun i x hx far => (app.trace i x hx).trans (out i x hx far)
  · intro i x hx
    obtain ⟨_,bound⟩ := app.bound _ (mul_pos hc (sub_pos.mpr hx.2))
    obtain ⟨z,Δ,eq,perW,_⟩ := (axes hr period hp).cylinder_pair
      (axes_span hr period hp) (app.per i) (app.per i) x
    have inside := (bound i _ hx le_rfl).1 z
    rw [eq,perW _]
    exact safe inside
  · exact fun i x hx => ⟨app.smooth i x hx,(law.equation (app.phys i x hx).2).self_of_nhds⟩
  intro b hb
  obtain ⟨a,ha,far⟩ := strong_exterior prof app out hb.1
  refine ⟨(all b hb).1,(all b hb).2.1,a,ha,?_⟩
  intro x hx outside
  have h : U x = f (longitudinal n x) := tendsto_nhds_unique_of_eventuallyEq
    (sol.values x ⟨hx.1,hx.2.trans_lt hb.2⟩) tendsto_const_nhds
    ((lim.eventually (lt_mem_nhds hb.2)).mono fun i hi => far i hi x hx outside)
  exact ⟨h,fun i hi => (far i hi x hx outside).trans h.symm⟩

end Cusp.Cartesian

namespace Cusp.FullClock
open Set Filter Cartesian SimpleWave StripNorm Strip MeasureTheory
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E} {f : ℝ → E}

structure PaperApprox (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (f : ℝ → E) (N : ℕ) (P D₀ T : ℝ) (U : Space 2 → E) (Ω : Set E) : Prop where
  exterior : ∀ x, time 2 x = 0 → D₀ ≤ |Cartesian.longitudinal 2 x-P| →
    U x = f (Cartesian.longitudinal 2 x)
  physical : ∃ (R : ℝ) (hr : 0 < R), PhysicalApproximation hr per per_pos A D f N P D₀ T U Ω

variable {Ω : Set E}

theorem PaperApprox.strong {N : ℕ} {P D₀ T : ℝ} {U : Space 2 → E}
    (h : PaperApprox A D f N P D₀ T U Ω) :
    ∃ (R : ℝ) (hr : 0 < R), StrongApproximation hr per per_pos A D f N P D₀ T U := by
  obtain ⟨R,hr,Tᵢ,W,hp,limit,perW,ex,_,rest⟩ := h.physical
  exact ⟨R,hr,Tᵢ,W,hp,limit,perW,ex,rest⟩

/-- Only agreement on the half-open time interval is needed. The weak
derivative identities use the values of the field only at order zero. -/
theorem PaperApprox.congr {N : ℕ} {P D₀ T : ℝ} {V U : Space 2 → E}
    (h : PaperApprox A D f N P D₀ T V Ω) (pos : 0 < T)
    (same : ∀ x, time 2 x ∈ Ico 0 T → V x = U x) :
    PaperApprox A D f N P D₀ T U Ω := by
  obtain ⟨out,R,hr,Tᵢ,W,hp,limit,perW,ex,inside,sm,point,slab⟩ := h
  refine ⟨?_,R,hr,Tᵢ,W,hp,limit,perW,ex,inside,sm,?_,?_⟩
  · intro x hx far
    exact (same x (by rw [hx]; exact ⟨le_rfl,pos⟩)).symm.trans (out x hx far)
  · intro x hx
    rw [← same x hx]
    exact point x hx
  intro b hb
  obtain ⟨cau,⟨v,smv,ev,jet⟩,a,ha,tail⟩ := slab b hb
  have he (x) (hx : time 2 x ∈ Icc 0 b) : V x = U x := same x ⟨hx.1,hx.2.trans_lt hb.2⟩
  refine ⟨cau,⟨v,smv,ev,?_⟩,a,ha,?_⟩
  · intro a' ha' lo up μ
    obtain ⟨j,hj,rest⟩ := jet a' ha'
    refine ⟨j,?_,rest⟩
    intro t ht
    refine ⟨(hj t ht).1.trans ?_,(hj t ht).2⟩
    apply Filter.Eventually.of_forall
    intro z
    apply he
    simpa only [Reg.liftCell,show ∀ z : Point 2,
      time 2 (Axes.origin e none t + spatial 2 z) = t from fun z => by
        simp [time,Axes.origin,e]] using ht
  · intro x hx far
    rw [← he x hx]
    exact tail x hx far

end Cusp.FullClock

namespace Cusp.Branch
open Set Filter Cartesian SimpleWave Strip StripNorm MeasureTheory FullClock
open scoped ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

local notation "n" => (2 : ℕ)

set_option maxHeartbeats 6800000 in
theorem Symmetric.paper_approximation (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) :
    ∃ σ : ℝ, 0 < σ ∧ σ < Plane.T w x₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ P D₀ : ℝ, ∃ η : ℝ, 0 < η ∧
    ∀ J : Init E, WeakPerturbation N per P D₀ J → size N P D₀ J ≤ η →
    ∀ (T : ℝ) (U : Space 2 → E), ClassicalLifespan per A D Ω T U →
      (∀ᵐ z ∂volume, U (spatial 2 z) = f (z 0) + J [] z) →
      PaperApprox A D f N P D₀ T U Ω := by
  obtain ⟨b,dir,datum,matrix,near⟩ := sys.branch prof
  obtain ⟨K,W,⟨problem⟩⟩ := sys.problem prof (by decide) b dir datum matrix near
  subst D
  obtain ⟨ref,_,run⟩ :=
    StripNorm.prefix_cusp_uniform_exterior (e := @e n) (t := none) (a := some 0)
      (y := fun i : Fin n => some i.succ) (θ := time n) (l := Cartesian.longitudinal n)
      problem.wave problem.tail problem.stationary problem.laws problem.hs problem.pos
      problem.symm (contDiff_norm_sq ℝ) problem.hd problem.p problem.hv problem.hadj
      problem.room Ω problem.ho problem.proj problem.inside problem.B₀ problem.hB₀
      problem.pos₀ problem.sym₀ problem.hA problem.hD problem.adjA problem.adjD
  have lc := sys.native_localExistence3 prof ref.width per per_pos
  obtain ⟨_,σ,_,_,_,_,_,_,hsub,hσ,hs,short⟩ := run (axes ref.width per per_pos)
    (axes_inj ref.width per per_pos) (axes_span ref.width per per_pos)
    (cylinderVolume ref.width per per_pos) (lc.compact_theory (p := b) sys)
    (fun sub law => prefix_convergence ref.width per_pos (p := b) sys prof sub law)
  refine ⟨σ,hσ,hs.trans_lt ref.time,?_⟩
  intro τ hτ small
  let s := Plane.T w x₀-τ
  obtain ⟨N₀,choose⟩ := short τ hτ small
  refine ⟨max N₀ (2*Weights.sob (n+1)+2),?_⟩
  intro N hN P D₀
  obtain ⟨old,room⟩ := max_le_iff.mp hN
  obtain ⟨k,L,pre,aux,H,compact,hHX,left,right,width,_,geo₂,_,_,_,_,_,_,_,_,_,
    _,_,hδ,hξ,_,_,_,_,_,solve⟩ := choose N old P D₀
  have safe := hHX.trans hsub
  obtain ⟨η,_,hη,_,radius⟩ := data_radius hδ hξ
  refine ⟨η,hη,?_⟩
  intro Z data low T U life trace
  let J := data.rows pre.lo pre.up f prof.smooth
  obtain ⟨ξ,hn,hx,mass,_⟩ := radius _ low
  have jets := data.supported ref.width per_pos pre.lo pre.up f prof.smooth
  have tr := data.trace pre.lo pre.up f prof.smooth
  have periods (j : Fin n) : pre.up j.succ - pre.lo j.succ = per j := by
    simpa only [lower,upper,Fin.cases_succ,sub_zero] using width j.succ (Fin.succ_ne_zero _)
  have energy := (data.cylinder_mass per_pos pre.lo pre.up periods left right f prof.smooth).le.trans mass
  obtain ⟨S,V,live,_,_,cell,stay,sol,out,path,dev,cont,_⟩ := solve ξ hn hx J jets energy
  have late := (lt_add_of_pos_right s (half_pos hτ)).trans_le live.1
  have onCell : ∀ᵐ z ∂Cell.cellVolume pre.lo pre.up,
      V (spatial n z.val) = f (z.val 0) + Z [] z.val := by
    simpa only [Reg.liftCell,Axes.origin,zero_smul,zero_add] using cell.1.symm.trans tr
  have periodic (i : Fin n) : Function.Periodic V (per i • e (some i.succ)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,limit,_⟩ := dev
    rw [← axes_period ref.width per per_pos]
    exact limit.per i
  have flow : ClassicalFlow per A b.D Ω S V := by
    intro q hq
    exact ⟨H,compact,safe,development_slab ref.width per_pos prof ref.positive dev
      periodic stay cont sol q hq.1 hq.2⟩
  have hs₀ : 0 < s := sub_pos.mpr (small.trans_lt (hs.trans_lt ref.time))
  have lv := flow.lifespan sys hs₀ late path
  have app := physical_development (p := b) sys prof geo₂ compact safe ref.positive
    room periods left right dev
  have init := data.cylinder_trace per_pos pre.lo pre.up periods left right f V periodic out onCell
  have ae : ∀ᵐ z ∂volume, V (spatial 2 z) = U (spatial 2 z) :=
    (init.and trace).mono fun _ hz => hz.1.trans hz.2.symm
  obtain ⟨le,same⟩ := lv.2.2 T life.1 U life.2.1 ae
  have rev := (life.2.2 S lv.1 V lv.2.1 (ae.mono fun _ hz => hz.symm)).1
  have eq : S = T := le_antisymm rev le
  subst S
  exact (show PaperApprox A b.D f N P D₀ T V Ω from ⟨out,_,ref.width,app⟩).congr life.1 same

#print axioms Symmetric.paper_approximation
end Cusp.Branch

