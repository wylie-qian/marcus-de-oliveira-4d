import MDO4.SpectralCubic

/-! Eliminate the common height from a complementary-minor quartic whose last two
height coefficients have the indicated quadratic factors. -/
namespace OMA.MDO4.GaleQuarticHeight

open Matrix SpectralCubic
open scoped Matrix

/-- On four affine rectangle products, the three coefficients of a pair are its
constant, mixed, and quadratic parts. -/
def pairCoefficients {R : Type*} [CommRing R] (a b c d : R) : Fin 3 → R :=
  ![a*c, a*d+b*c, b*d]

theorem pair_eval {R : Type*} [CommRing R] (a b c d m : R) :
    let v := pairCoefficients a b c d
    (a+m*b)*(c+m*d) = v 0 + m*v 1 + m^2*v 2 := by
  dsimp [pairCoefficients]
  ring

/-- Coefficients in the height of the discriminant of three quadratic polynomials. -/
def discriminantCoefficients {R : Type*} [CommRing R] (x y z : Fin 3 → R) : Fin 5 → R :=
  let s := fun i => x i - y i - z i
  ![s 0 ^ 2 - 4*y 0*z 0,
    2*s 0*s 1 - 4*(y 0*z 1+y 1*z 0),
    s 1 ^ 2 + 2*s 0*s 2 - 4*(y 0*z 2+y 1*z 1+y 2*z 0),
    2*s 1*s 2 - 4*(y 1*z 2+y 2*z 1),
    s 2 ^ 2 - 4*y 2*z 2]

theorem discriminant_eval {R : Type*} [CommRing R] (x y z : Fin 3 → R) (m : R) :
    let atHeight := fun v : Fin 3 → R => v 0 + m*v 1 + m^2*v 2
    let c := discriminantCoefficients x y z
    (atHeight x - atHeight y - atHeight z)^2 - 4*atHeight y*atHeight z =
      c 0 + m*c 1 + m^2*c 2 + m^3*c 3 + m^4*c 4 := by
  dsimp [discriminantCoefficients]
  ring

/-- Substitute the spectral height into a cubic whose quadratic and cubic coefficients
are multiples of k and k squared. This also applies when the height invariant vanishes. -/
theorem eliminate {R : Type*} [CommRing R] (k h m a b c d : R)
    (hh : h = k*m)
    (hr : a + m*b + m^2*(k*c) + m^3*(k^2*d) = 0) :
    k*a + h*b + h^2*c + h^3*d = 0 := by
  rw [hh]
  linear_combination k * hr

/-- Spectral matching scores have the required height relation in the polynomial chamber. -/
theorem height_of_rank_two (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    (g : Fin 14 → ℝ) (m : ℝ)
    (hs : (fun i => (coordinates A i).re) = m • ones - g) :
    cubic g / 6 = (quadratic g / 2) * m := by
  have hc := (real_constraints_of_rank_le_two A hA).1
  change cubic (fun i => (coordinates A i).re) = 0 at hc
  rw [hs, cubic_negShift] at hc
  linarith only [hc, mul_comm m (quadratic g)]

/-- A signed section factor is zero at every genuine score satisfying the quartic and
its coefficient comparison. Neither the quadratic invariant nor the common height is divided out. -/
theorem signed_section_zero (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.rank ≤ 2)
    (g : Fin 14 → ℝ) (m : ℝ)
    (hs : (fun i => (coordinates A i).re) = m • ones - g)
    (a b c d ell q : ℝ) (hell : ell ≠ 0)
    (hr : a + m*b + m^2*((quadratic g/2)*c) + m^3*((quadratic g/2)^2*d) = 0)
    (hcompare : (quadratic g/2)*a + (cubic g/6)*b + (cubic g/6)^2*c +
      (cubic g/6)^3*d = -12*ell*q) : q = 0 := by
  have h := eliminate (quadratic g/2) (cubic g/6) m a b c d (height_of_rank_two A hA g m hs) hr
  rw [hcompare] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hell)

end OMA.MDO4.GaleQuarticHeight
