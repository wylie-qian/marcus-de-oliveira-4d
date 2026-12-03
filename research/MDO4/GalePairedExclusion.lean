import MDO4.GaleQuarticHeight
import MDO4.GaleScoreRectangle

/-! Every covering pairing gives a sign test on the cleared matching scores. -/
namespace OMA.MDO4.GalePairedExclusion

open Matrix SpectralCubic
open PairedMatchingDiscriminant (Four diamond pairedDiscriminant)
open GaleScoreRectangle (scoreRectangle)
open scoped BigOperators

private def product {R : Type*} [CommRing R] (x : Fin 14 → R) (l : Fin 8 → Fin 8)
    (i j k m : Fin 8) : R :=
  scoreRectangle x (diamond (l 0) (l 1) (l i) (l j)) (diamond (l 2) (l 3) (l k) (l m)) *
    scoreRectangle x (diamond (l 0) (l 1) (l k) (l m)) (diamond (l 2) (l 3) (l i) (l j))

/-- The unsigned discriminant for any ordering of the eight labels. -/
def delta {R : Type*} [CommRing R] (x : Fin 14 → R) (l : Fin 8 → Fin 8) : R :=
  let a := product x l 4 5 6 7
  let b := product x l 4 6 5 7
  let c := product x l 4 7 5 6
  a^2+b^2+c^2-2*(a*b+a*c+b*c)

private theorem map_diamond (l : Fin 8 → Fin 8) (i j k m : Fin 8) :
    diamond (l i) (l j) (l k) (l m) = l ∘ diamond i j k m := by
  funext t
  fin_cases t <;> rfl

private theorem append_map (l : Fin 8 → Fin 8) (I J : Four (Fin 8)) :
    Fin.append (l ∘ I) (l ∘ J) = l ∘ Fin.append I J := by
  funext t
  refine Fin.addCases ?_ ?_ t
  · intro i
    simp [Function.comp_apply, Fin.append_left]
  · intro i
    simp only [Function.comp_apply, Fin.append_right]

/-- The geometric sign holds for every covering labelling. -/
theorem nonneg_of_rank_two (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2)
    (x : Fin 14 → ℝ) (hx : (fun i => (coordinates A i).re) = x)
    (l : Fin 8 → Fin 8) (hl : Function.Surjective l) : 0 ≤ delta x l := by
  obtain ⟨P,hP⟩ := GaleScoreRectangle.exists_score_rectangles A hr hx
  have he (a b c d : Fin 8)
      (h : Function.Surjective (Fin.append (diamond 0 1 a b) (diamond 2 3 c d))) :
      scoreRectangle x (diamond (l 0) (l 1) (l a) (l b)) (diamond (l 2) (l 3) (l c) (l d)) =
        PairedMatchingDiscriminant.rectangle P
          (diamond (l 0) (l 1) (l a) (l b)) (diamond (l 2) (l 3) (l c) (l d)) := by
    apply hP
    rw [map_diamond, map_diamond, append_map]
    exact hl.comp h
  change 0 ≤ pairedDiscriminant (scoreRectangle x) (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) (l 6) (l 7)
  have hn := PairedMatchingDiscriminant.nonneg P (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) (l 6) (l 7)
  unfold pairedDiscriminant at hn ⊢
  rw [he 4 5 6 7 (by decide +kernel), he 6 7 4 5 (by decide +kernel),
    he 4 6 5 7 (by decide +kernel), he 5 7 4 6 (by decide +kernel),
    he 4 7 5 6 (by decide +kernel), he 5 6 4 7 (by decide +kernel)]
  exact hn

theorem delta_smul {R : Type*} [CommRing R] (a : R) (x : Fin 14 → R) (l : Fin 8 → Fin 8) :
    delta (a • x) l = a^8 * delta x l := by
  simp only [delta,product,GaleScoreRectangle.scoreRectangle_smul]
  ring

noncomputable def clearedScore (g : Fin 14 → ℝ) : Fin 14 → ℝ :=
  (cubic g/6) • ones - (quadratic g/2) • g

/-- The denominator-free discriminant on a genuine gap is nonnegative even at zero height invariant. -/
theorem nonneg_of_gap (A : Matrix (Fin 4) (Fin 4) ℂ) (hr : A.rank ≤ 2)
    (g : Fin 14 → ℝ) (m : ℝ) (hx : (fun i => (coordinates A i).re) = m • ones - g)
    (l : Fin 8 → Fin 8) (hl : Function.Surjective l) : 0 ≤ delta (clearedScore g) l := by
  have hh := GaleQuarticHeight.height_of_rank_two A hr g m hx
  have he : clearedScore g = (quadratic g/2) • (fun i => (coordinates A i).re) := by
    rw [clearedScore, hh, hx]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones]
    ring
  rw [he, delta_smul]
  exact mul_nonneg (by positivity) (nonneg_of_rank_two A hr _ rfl l hl)

/-- A strictly negative label test excludes every possible height of the same gap. -/
theorem no_normalized_lift (g : Fin 14 → ℝ) (l : Fin 8 → Fin 8) (hl : Function.Surjective l)
    (h : delta (clearedScore g) l < 0) :
    ¬ ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (m : ℝ), A.rank ≤ 2 ∧
      (fun i => (coordinates A i).re) = m • ones - g := by
  rintro ⟨A,m,hr,hx⟩
  exact (not_lt_of_ge (nonneg_of_gap A hr g m hx l hl)) h

/-- A nonnegative combination of covering tests may certify a common exclusion region. -/
theorem no_normalized_lift_of_weighted_neg {ι : Type*} [Fintype ι]
    (g : Fin 14 → ℝ) (l : ι → Fin 8 → Fin 8) (hl : ∀ i, Function.Surjective (l i))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i * delta (clearedScore g) (l i) < 0) :
    ¬ ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (m : ℝ), A.rank ≤ 2 ∧
      (fun i => (coordinates A i).re) = m • ones - g := by
  rintro ⟨A,m,hr,hx⟩
  apply (not_lt_of_ge ?_) hn
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (nonneg_of_gap A hr g m hx (l i) (hl i))

end OMA.MDO4.GalePairedExclusion
