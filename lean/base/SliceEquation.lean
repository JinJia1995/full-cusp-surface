import NativeRun
import Germ
import PeriodicData

/-!
# The physical equation near a slice

At a time strictly between the endpoints, the slice equation holds on
a neighborhood by continuity of the time coordinate. At the upper
endpoint we use a later representative with the same germ. A period
chosen separately at each nearby point transfers the equation from
the prescribed slice to the point itself.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain MeasureTheory
open scoped Topology

variable {κ ι E : Type} {D Z : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace Z] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E} {θ : D →L[ℝ] ℝ}
  {A : E → E →L[ℝ] E} {period : ι → D} {t₀ T Tmax : ℝ} {F : Ico t₀ T → D → E}
  {d n : ℕ} {K : Set (Q ι E)} {μ : Measure Z} {initial U : D → E}

theorem NativeRun.slice_equation_of_germs
    (run : NativeRun e t a y b A period t₀ T Tmax F d K μ n initial U)
    (gluing : ∀ v j : Ico t₀ T, (j : ℝ) ≤ v → ∀ x, θ x = (j : ℝ) → F v =ᶠ[𝓝 x] F j)
    (reps : ∀ v x, θ x ∈ Ioo t₀ T → ∃ z Δ, x = run.slices (θ x) z + Δ ∧ Function.Periodic (F v) Δ)
    (v : Ico t₀ T) (x : D) (hx : θ x ∈ Ioc t₀ (v : ℝ)) :
    ∀ᶠ p in 𝓝 x, mixed e [t] (F v) p + A (F v p) (mixed e [a] (F v) p) +
      (∑ i, b.D i (F v p) (mixed e [y i] (F v) p)) = 0 := by
  obtain ⟨w,hw,eq⟩ : ∃ w : Ico t₀ T, θ x < (w : ℝ) ∧ F v =ᶠ[𝓝 x] F w := by
    rcases hx.2.lt_or_eq with h | h
    · exact ⟨v,h,EventuallyEq.rfl⟩
    · obtain ⟨s,hs,hT⟩ := exists_between v.property.2
      let w : Ico t₀ T := ⟨s,v.property.1.trans hs.le,hT⟩
      exact ⟨w,h.trans_lt hs,(gluing w v hs.le x h).symm⟩
  have near : ∀ᶠ p in 𝓝 x, θ p ∈ Ioo t₀ (w : ℝ) :=
    (θ.continuous.tendsto x).eventually (Ioo_mem_nhds hx.1 hw)
  filter_upwards [near,eq.eventuallyEq_nhds] with p hp same
  obtain ⟨z,Δ,place,hΔ⟩ := reps w p ⟨hp.1,hp.2.trans w.property.2⟩
  let p₀ := run.slices (θ p) z
  have value : F v p = F w p₀ :=
    same.eq_of_nhds.trans ((congrArg (F w) place).trans (hΔ p₀))
  have shift : F w = fun u => F w (u + Δ) := funext fun u => (hΔ u).symm
  have der (i : κ) : mixed e [i] (F v) p = mixed e [i] (F w) p₀ := by
    have h := (congrArg (mixed e [i]) shift).trans (mixed_translate e [i] (F w) Δ)
    exact (Germ.mixed_eventuallyEq e [i] same).eq_of_nhds.trans
      ((congrArg (mixed e [i] (F w)) place).trans (congrFun h p₀).symm)
  simp only [der,value]
  exact ((run.solution w).2.2 _ (Ioo_subset_Icc_self hp) z).2.2

end Cusp.StripNorm
