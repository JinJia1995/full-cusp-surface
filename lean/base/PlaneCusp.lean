import PointwiseCusp
import PlaneTests

/-!
# The cusp on a longitudinal line of a single physical solution

The plane datum fixes all four boundary trajectories before choosing
the perturbation. The field is smooth on the open time interval. A
specific smooth change of the time coordinate supplies the extensions
needed on closed subintervals. All label identities, as well as the
two-sided estimate in physical distance, refer to the original field.
-/
namespace Cusp.StripNorm
open Filter MeasureTheory Slice Weights Chain Frame Equivalence Set Strip SimpleWave FromGraph
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type} {D I : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype κ] [DecidableEq κ]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {θ l : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {K W : Set (Q ι E)} {M H : ℝ}
  {n : ℕ} {lo up : Point n} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

variable [CompleteSpace D]

set_option maxHeartbeats 16000000 in
theorem UniformTest.plane_cusp
    (u : UniformTest b S K M H)
    (wave : Datum b A f w x₀)
    (laws : SymbolLaws b S A K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hnorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2))
    (hd : 2 ≤ n+1) (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (room : (f x₀, (0,0), 0, 0) ∈ interior K) :
    ∃ (ref : Reference b f w x₀ K) (win : ShapeWindow ref) (σ : ℝ), 0 < σ ∧ σ ≤ ref.r ∧
    ∀ {lo up : Point n} (ax : Axes e t a y θ l lo up ref.r)
      (τ : ℝ), 0 < τ → τ ≤ σ →
    let tstar := Plane.T w x₀
    let t₀ := tstar - τ
    let Tmax := tstar + τ
    let C := ref.corridor
    let r := planeState ι l θ (f ∘ ref.ξ) ref.ξ (w ∘ ref.ξ)
    let ψ := planePosition l θ ref.ξ (w ∘ ref.ξ)
    let X := ax.point
    let c := ref.c
    let U₀ := f x₀
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {x : I → D} {k : ℕ} {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}
      (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀)
      (pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N w.L)
      (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k)
      (cut : D → ℝ), Reg.Handoff pre aux first t₀ cut →
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ ≤ c/50 ∧ 0 < δ ∧
    ∀ (T : ℝ) (ξ : ℝ), t₀ < T → 0 ≤ ξ → ξ ≤ 1 → ξ ≤ win.tol →
    ∀ (u₁ v₁ u₂ v₂ : D → E), Reg.Prepared pre aux ax.k cut U₀ u₁ v₁ u₂ v₂ →
    Reg.mass e t N pre.lo pre.up (Axes.origin e t) ax.L u₁ v₁ 0 ≤ (ξ*δ)^2 →
    ∀ field : D → E,
    let F := prefixField θ (e t) t₀ (min T Tmax) field
    (∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w) →
    (∀ x, θ x ∈ Ioo 0 (min T Tmax) → ContDiffAt ℝ ∞ field x) →
    (∀ v : Ico t₀ (min T Tmax),
      PlaneTests ref ax w first second u₁ v₁ u₂ v₂ (F v) τ v) →
    ∀ {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
      (run : NativeRun e t a y b A ax.period t₀ (min T Tmax) Tmax F (n+1) K μ n u₁ u₂),
    (∀ v z, θ (run.Y v z) = (v : ℝ)) →
    (∀ s ∈ Ioo t₀ (min T Tmax), ∀ z p, ∃ u, run.slices s u = ax.labelLine s z p) →
    (∀ v, ∀ z ∈ run.center v, ∃ z' p, p ∈ Icc (C.left v) (C.right v) ∧
      X v z' + (p-l (X v z')) • e a = run.Y v z) →
    (∀ v : Ico t₀ (min T Tmax), RootRange ax b U₀ C field t₀ v K) ∧
    (∀ v : Ico t₀ (min T Tmax), Increasing ax b C field t₀ v) ∧
    (∀ s ∈ Ico t₀ (min T Tmax), ∀ z p, p ∈ Icc (C.left s) (C.right s) →
      (1+c)⁻¹ ≤ branchSlope e a l b field (X s z) p) ∧
    ∃ (h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S X r θ l A U₀ ax.period t₀ v)
      (g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S X r l A U₀ ax.period t₀ Tmax)
      (J : ℝ → Icc lo up → ℝ),
    (∀ v, OnCorridor C (F v) (h v)) ∧ SameFibers h ∧ (∀ v, Realizes (h v) (g v)) ∧
    FieldLabels ax field C g J ∧
    (∀ v : Ico t₀ (min T Tmax), ∀ s ∈ Icc t₀ (v : ℝ), graphJ (g v).q X s = J s ∧
      (g v).energy (Cell.cellVolume lo up) (n+1) N ψ s ≤ ξ/2 ∧
      (g v).low (n+1) ψ s ≤ ξ*(c/100)) ∧
    T < Tmax ∧ |T-tstar| ≤ ξ*(ρ/2)/c ∧
    ∃ G P₁ : Icc lo up → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      Continuous P₁ ∧ TendstoUniformly (fun v z => (g v).φ (X v z)) P₁ atTop ∧
      (∀ v z, |((g v).φ (X v z) - ψ (X v z)) - (P₁ z - ψ (X T z))| ≤ ξ*(c/100)*(T-v)) ∧
      (∀ z, |P₁ z - ψ (X T z)| ≤ ξ*(c/100)) ∧ Longitudinal ax win ξ G P₁ ∧
      AlongLabels ax (fun _ => field) h g J G P₁ c ∧ EulerianRate ax win field g T G ∧
      PointwiseCusp ax win field g T G ∧
      ∃ z, G z = 0 ∧ Breakdown h g z c ∧
        Tendsto (fun v => ‖directional e a field (graphMap e a l (g v).φ (X v z))‖)
          atTop atTop ∧ ∀ s ∈ Ico t₀ T,
        c*(T-s) ≤ leastSpacing J s ∧ leastSpacing J s ≤ J s z ∧
        J s z ≤ ((1+1/20)*c)*(T-s) := by
  obtain ⟨ref,win,step⟩ := u.physical_cusp (I := I) (e := e) (t := t) (a := a) (y := y)
    (θ := θ) (l := l) wave laws hs hnorm hd p hv hadj room
  obtain ⟨σ,hσ,hσr,window⟩ := ref.corridor_time wave
  refine ⟨ref,win,σ,hσ,hσr,?_⟩
  intro lo up ax τ hτ short tstar t₀ Tmax C r ψ X c U₀
  have hsmall := short.trans hσr
  have ht : 0 < t₀ := sub_pos.mpr (hsmall.trans_lt ref.time)
  obtain ⟨start,order⟩ := window τ hτ short
  obtain ⟨N₀,estimate⟩ := step ax τ hτ hsmall
  refine ⟨N₀,?_⟩
  intro N hN x k U V Φ Ψ P Q₀ w' pre aux first second cut join
  obtain ⟨ρ,d₁,hρ,hρc,h₁,applyStep⟩ :=
    estimate N hN w' pre aux first second cut join 1 (ref.r/2) one_pos (half_pos ref.width)
  obtain ⟨d₂,h₂,budget⟩ :=
    PlaneTests.budget ref wave ax w' first second join hτ hsmall start order
  have hδ := lt_min h₁ h₂
  refine ⟨ρ,min d₁ d₂,hρ,hρc,hδ,?_⟩
  intro T ξ hT hx hx' tiny u₁ v₁ u₂ v₂ sol mass field F span smooth tests Z inst μ run read
    slices cover
  have init₁ := mass.trans (pow_le_pow_left₀ (mul_nonneg hx hδ.le)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hx) 2)
  have init₂ := mass.trans (pow_le_pow_left₀ (mul_nonneg hx hδ.le)
    ((mul_le_of_le_one_left hδ.le hx').trans (min_le_right _ _)) 2)
  have regular (v) : ContDiff ℝ ∞ (F v) := prefixField_smooth ax.time ht smooth v
  have agree (v : Ico t₀ (min T Tmax)) (x) (hx : θ x ∈ Icc t₀ (v : ℝ)) :
      F v =ᶠ[𝓝 x] field := prefixField_germ θ (e t) t₀ _ field v ht hx
  have gluing (v j : Ico t₀ (min T Tmax)) (le : (j : ℝ) ≤ v) (x) (hx : θ x = j) :
      F v =ᶠ[𝓝 x] F j :=
    (agree v x (by rw [hx]; exact ⟨j.property.1,le⟩)).trans
      (agree j x (by rw [hx]; exact ⟨j.property.1,le_rfl⟩)).symm
  have physical (v : Ico t₀ (min T Tmax)) :=
    budget u₁ v₁ u₂ v₂ sol init₂ (F v) v (lt_min_iff.mp v.property.2).2.le (regular v) (tests v)
  obtain ⟨range,pos,bound,h,g,J,align,same,ok,en,late,time,G,P₁,cont,lim,nonneg,pc,pl,err,dev,
    shape,along,z,zero,shock,_,rate⟩ :=
    applyStep T ξ hT hx hx' tiny u₁ v₁ u₂ v₂ sol init₁ C F span regular physical gluing
      run read slices cover
  obtain ⟨inside,inc,lower⟩ := field_transfer ax b U₀ C K c agree range pos bound
  have spacing (v : Ico t₀ (min T Tmax)) (s) (hs' : s ∈ Icc t₀ (v : ℝ)) := (en v s hs').1
  have labels := Realizes.field_labels agree align ok spacing
  have physicalRate := along.field agree
  have eulerian := Realizes.eulerian_rate ax win ok (fun v => spacing v v ⟨v.property.1,le_rfl⟩)
    late shock.projection shape physicalRate
  have pointwise := Realizes.pointwise_cusp ax win ok cont labels shape eulerian
  obtain ⟨_,_,atLabel⟩ := physicalRate.2
  exact ⟨inside,inc,lower,h,g,J,align,same,ok,labels,en,late,time,G,P₁,cont,lim,nonneg,pc,
    pl,err,dev,shape,physicalRate,eulerian,pointwise,z,zero,shock,
    (atLabel z).2.2.2.mpr zero,rate⟩

end
end Cusp.StripNorm
