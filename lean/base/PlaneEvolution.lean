import OuterTransfer
import ChooseReference
import EarlyFaces
import PreTube
import EarlyCylinder

/-!
# The two reference solutions

Before the restart the plane solution gives the entire entrance
trace. The auxiliary datum replaces its central part by a constant.
A solution from this datum supplies both side traces because the
comparison bands stay outside the modified interval. The same solution
provides the reference bounds on the auxiliary cell.
-/
namespace Cusp.Reg
open Set Frame Normal SimpleWave Strip
open scoped ContDiff

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq κ] [Fintype κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n}
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)} {ref : Reference b f w x₀ K}
  {ax : Axes e t a y θ l lo up ref.r}
  {pre aux : Region e t (Axes.origin e t) ax.L E k N L}
  {ν α d τ σ C : ℝ}

local notation "T₀" => Plane.T w x₀
local notation "p₀" => ref.track T₀ 0
local notation "V₁" => (f ∘ preLabel w x₀ α (T₀-τ) θ l)
local notation "g₂" => modify (restartCut l p₀ d) (f x₀) V₁

theorem Geometry.references (geo : Geometry ax pre b A ν) (geo₂ : Geometry ax aux b A ν)
    (wave : Datum b A f w x₀) (ha : 0 < α) (upper : ∀ q, α * deriv w q ≤ 1)
    (hd : 0 < d) (h0 : T₀-τ ∈ Ico 0 T₀)
    (range : ∀ q, f q ∈ pre.sys.W) (range₂ : ∀ q, f q ∈ aux.sys.W)
    (O : D → E) (sm : ContDiff ℝ ∞ O)
    (planar : ∀ x y, θ x = θ y → l x = l y → O x = O y)
    (valid : ∀ x, |θ x-T₀| ≤ σ → d ≤ |l x-Plane.X w T₀ x₀| →
      (∃ q, O x = f q) ∧
      (∀ q, Plane.X w (θ x) q = l x → O x = f q) ∧
      ∀ {k N : ℕ} {B : ℝ} {o : ℝ → D} {L : Point n →L[ℝ] D}
        (region : Region e t o L E k N B),
        region.Compatible a y b A → Solves e t region.dir region.C O x)
    (short : τ < σ) (stop : pre.stop = T₀-τ) (restart : aux.start = T₀-τ)
    (finish : aux.stop = T₀+τ)
    (widths : ∀ i, i ≠ ax.k → aux.up i - aux.lo i = up i - lo i)
    (sep : ∀ s ∈ Icc (T₀-τ) (T₀+τ),
      (ref.corridor.left s ≤ p₀-3*d ∧ p₀+3*d ≤ ref.corridor.right s) ∧
      ν*(s-(T₀-τ)) ≤ d ∧
      ∀ u ∈ Icc (-(3*ref.r/2)) (-(ref.r/4)) ∪ Icc (ref.r/4) (3*ref.r/2),
        3*d ≤ |ref.track s u-p₀|)
    {first : MovingRegion pre ax.k} {second : MovingRegion aux ax.k}
    (entrance : BoxContains ax first (T₀-τ) (ref.corridor.m (T₀-τ)) (ref.corridor.M (T₀-τ)))
    (boxStart : BoxContains ax second (T₀-τ) (ref.corridor.m (T₀-τ)) (ref.corridor.M (T₀-τ)))
    (boxFinish : BoxContains ax second (T₀+τ) (ref.corridor.m (T₀+τ)) (ref.corridor.M (T₀+τ)))
    (solve : ReferenceTube ax aux g₂) :
    Segment ax pre (f ∘ l) pre.stop V₁ ∧
      ∃ Z, aux.Cauchy g₂ Z ∧ aux.Reference Z ∧
        Cone.Transverse aux.lo aux.up (Axes.origin e t) ax.L ax.k aux.start aux.stop Z Z ∧
        ReferenceSlabs ref ax A first second V₁ Z τ := by
  obtain ⟨δ,hδ,plane,init⟩ := geo.pre_tube wave ha upper h0 range
  have segment : Segment ax pre (f ∘ l) pre.stop V₁ := by
    rw [stop]
    exact ⟨⟨δ,hδ,plane⟩,init⟩
  obtain ⟨ε,he,Z,tube,trace,cauchy,room⟩ := solve
  rw [restart,finish] at tube
  rw [restart] at trace
  have transfer := geo₂.outer_transfer (ref := ref) wave ha upper hd h0 range₂ O sm planar valid
    short tube he trace
  refine ⟨segment,Z,cauchy,room,transverse_of_period ax _ _ _ _ widths tube.per tube.per,
    geo.law,geo₂.law,finish.ge,entrance,boxStart,boxFinish,
    plane_track wave ref θ l ha upper h0 _ _,?_,?_⟩
  · exact fun s hs => transfer s hs (sep s hs).2.1 _ _
      (fun u hu => (sep s hs).2.2 u (Or.inl hu))
  · exact fun s hs => transfer s hs (sep s hs).2.1 _ _
      (fun u hu => (sep s hs).2.2 u (Or.inr hu))

end Cusp.Reg
