import AutoBoxes
import StateBuffer

/-!
# Comparison cells from a single symmetric system

Restrict the coefficient estimates to a compact neighborhood of the
plane states for the first interval. Use the full compact state set
after the entrance. Both restrictions have the same propagation speed.
The integer k is chosen after the order N of the comparison energy.
-/
namespace Cusp.Reg
open Set Filter Chain Frame Normal FromGraph SimpleWave Strip StripNorm Entry Weights MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}

variable {dir : Fin (n+1) → κ}
  {C : Fin (n+1) → E → E →L[ℝ] E} {B : E → LocalEnergy.Form E}
  {F : Fin (n+1) → E → LocalEnergy.Form E}

def System.onCompact (s : System e t dir C B F 0 0)
    {H : Set E} (compact : IsCompact H) (inside : H ⊆ s.W)
    (order : N ≤ 2*k+1) : System e t dir C B F k N :=
  { s with
    W := H
    compact := compact
    order := order
    hC := fun j w hw => s.hC j w (inside hw)
    hB := fun w hw => s.hB w (inside hw)
    hF := fun j w hw => s.hF j w (inside hw)
    sym := fun w hw => s.sym w (inside hw)
    symF := fun j w hw => s.symF j w (inside hw)
    fact := fun j w hw => s.fact j w (inside hw)
    metric := fun w hw => s.metric w (inside hw) }

variable [FiniteDimensional ℝ E] {Ω outer : Set E} {f : ℝ → E} {ν t₀ Tmax x₀ : ℝ}

set_option maxHeartbeats 3000000 in
theorem physical_boxes (ax : Axes e t a y θ l lo up R)
    (span : ∀ x, ∃ w, x = Axes.origin e t (θ x) + ax.L w)
    (dir : Fin (n+1) → κ) (normal : ∀ j, ax.L (Pi.single j 1) = e (dir j))
    (law : ∀ z : E, ∀ d : κ → E, (∑ j, C j z (d (dir j))) =
      A z (d a) + ∑ i, b.D i z (d (y i)))
    (sys : System e t dir C B F 0 0) (hL : sys.L ≤ L) (hν : 0 ≤ ν) (speed : sys.Speed ax.k ν)
    (ho : IsOpen Ω) (domain : Ω ⊆ sys.W) (hf : Continuous f)
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y)
    (inside : ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, f x₀ + u • (f q - f x₀) ∈ Ω)
    (compact : IsCompact outer) (sub : outer ⊆ Ω)
    (hN : 2*sob (n+1)+1 + sob (n+1) ≤ N) (ht₀ : 0 ≤ t₀) (htmax : t₀ ≤ Tmax)
    (m₁ M₁ m₂ M₂ P D₀ : ℝ) :
    ∃ k : ℕ, ∃ (pre aux : Region e t (Axes.origin e t) ax.L E k N L)
      (first : MovingRegion pre ax.k) (second : MovingRegion aux ax.k),
      pre.start = 0 ∧ pre.stop = t₀ ∧ aux.start = t₀ ∧ aux.stop = Tmax ∧
      first.d.left t₀ ≤ aux.lo ∧ aux.up ≤ first.d.right t₀ ∧
      (∀ i, i ≠ ax.k → pre.up i - pre.lo i = up i - lo i) ∧
      (∀ i, i ≠ ax.k → aux.up i - aux.lo i = up i - lo i) ∧
      aux.lo ax.k < P-(D₀+ν*pre.stop) ∧ P+(D₀+ν*pre.stop) < aux.up ax.k ∧
      Geometry ax pre b A ν ∧ Geometry ax aux b A ν ∧
      pre.dir = aux.dir ∧ pre.C = aux.C ∧
      (∀ q, Metric.closedBall (f q) pre.gap ⊆ pre.sys.W) ∧
      BoxContains ax first t₀ m₁ M₁ ∧ BoxContains ax second t₀ m₁ M₁ ∧
      BoxContains ax second Tmax m₂ M₂ ∧ pre.sys.W ⊆ Ω ∧ Ω ⊆ aux.sys.W ∧
      (∀ u ∈ outer, Metric.closedBall u aux.gap ⊆ aux.sys.W) := by
  obtain ⟨H,hH,safe,δ,hδ,room⟩ := segment_buffer hf stationary ho inside
  obtain ⟨γ,hγ,pad⟩ := compact_gap compact ho sub
  let k := N - sob (n+1)
  have ord : k + sob (n+1) ≤ N := by unfold k; omega
  have limit : N ≤ 2*k+1 := by unfold k; omega
  let s₁ := sys.onCompact hH (safe.trans domain) limit
  let s₂ := sys.onCompact sys.compact Subset.rfl limit
  have speed₁ : s₁.Speed ax.k ν := fun z hz => speed z (domain (safe hz))
  have speed₂ : s₂.Speed ax.k ν := speed
  obtain ⟨pre,aux,first,second,start,stop,restart,finish,left,right,widths,widths₂,
      left₀,right₀,geo,geo₂,eqns,eqC,entrance,boxStart,boxFinish,W₁,W₂,g₁,g₂⟩ :=
    auto_boxes ax dir normal span law s₁ s₂ (L := L) hL hL ord hν speed₁ speed₂
      ht₀ htmax m₁ M₁ m₂ M₂ P D₀ hδ hγ
  refine ⟨k,pre,aux,first,second,start,stop,restart,finish,left,right,widths,widths₂,
    left₀,right₀,geo,geo₂,eqns,eqC,?_,entrance,boxStart,boxFinish,?_,?_,?_⟩
  · intro q
    rw [g₁,W₁]
    have h := room q 1 (right_mem_Icc.mpr zero_le_one)
    rw [one_smul,add_comm,sub_add_cancel] at h
    exact h
  · rw [W₁]
    exact safe
  · rw [W₂]
    exact domain
  · intro u hu
    rw [g₂,W₂]
    exact (pad u hu).trans domain

end
end Cusp.Reg
