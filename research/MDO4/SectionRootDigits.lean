import MDO4.ReducedHeightValue
import Mathlib.Data.Int.Sqrt

/-! Recover sparse signed matching coefficients from a single integer determinant. -/
namespace OMA.MDO4.SectionRootDigits

open SectionPolynomial (Term)
open TripleKroneckerValue (gap)

def digit (n : ℤ) : ℤ := (n+128)%256-128

def tail (n : ℤ) : ℤ := (n-digit n)/256

def pack : List ℤ → ℤ
  | [] => 0
  | c::l => c+256*pack l

def unpack : ℕ → ℤ → List ℤ
  | 0, _ => []
  | n+1, v => digit v :: unpack n (tail v)

theorem digit_add (q c : ℤ) (hl : -128 ≤ c) (hh : c < 128) : digit (c+256*q) = c := by
  unfold digit
  omega

theorem tail_add (q c : ℤ) (hl : -128 ≤ c) (hh : c < 128) : tail (c+256*q) = q := by
  rw [tail,digit_add q c hl hh]
  omega

theorem unpack_pack (l : List ℤ) (h : ∀ c ∈ l, -128 ≤ c ∧ c < 128) :
    unpack l.length (pack l) = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨hl,hh⟩ := h c List.mem_cons_self
    simp only [List.length_cons,pack,unpack,digit_add _ _ hl hh,tail_add _ _ hl hh]
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

/-- A constant coefficient of one distinguishes the two possible square roots. -/
def orient (u : ℤ) : ℤ := if u%256=1 then u else -u

theorem orient_abs (q : ℤ) (h : q%256 = 1) : orient |q| = q := by
  by_cases hq : 0 ≤ q
  · simp [orient,abs_of_nonneg hq,h]
  · rw [abs_of_neg (lt_of_not_ge hq)]
    have hn : (-q)%256 ≠ 1 := by omega
    simp [orient,hn]

def point (s : ℕ) (i : Fin s) : ℤ := (256:ℤ)^(4^(s-1-i.val))

/-- In this evaluation the reduced determinant is minus 1296 times the matching quadratic
squared times the signed matching value squared. -/
def signedRoot {s : ℕ} (axes : Fin s → Fin 13) : ℤ :=
  let x := point s
  let k := SpectralCubic.quadratic (gap axes x)
  let det := ExactDeterminant.evaluateFast (ReducedHeightValue.matrix axes x)
  let sq := (-det)/(1296*k^2)
  orient (Int.sqrt sq)

/-- A verified determinant square and a unit constant digit determine the signed value. -/
theorem signedRoot_of_det {s : ℕ} (axes : Fin s → Fin 13) (q : ℤ)
    (hk : SpectralCubic.quadratic (gap axes (point s)) ≠ 0)
    (hd : ExactDeterminant.evaluateFast (ReducedHeightValue.matrix axes (point s)) =
      -(3 : ℤ)^4*(SpectralCubic.quadratic (gap axes (point s)))^2*(4*q)^2)
    (hc : q%256 = 1) : signedRoot axes = q := by
  let k := SpectralCubic.quadratic (gap axes (point s))
  have hn : (1296:ℤ)*k^2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hk)
  have h : -ExactDeterminant.evaluateFast (ReducedHeightValue.matrix axes (point s)) =
      (1296*k^2)*(q*q) := by
    rw [hd]
    dsimp only [k]
    ring
  change orient (Int.sqrt ((-ExactDeterminant.evaluateFast (ReducedHeightValue.matrix axes (point s)))/(1296*k^2))) = q
  rw [h,Int.mul_ediv_cancel_left _ hn,Int.sqrt_eq,Int.natCast_natAbs,orient_abs q hc]

private def powers (s index : ℕ) (i : Fin s) : ℕ := index / (4^(s-1-i.val)) % 4

private def read {s : ℕ} : ℕ → ℕ → ℤ → List (Term s) → List (Term s)
  | 0, _, _, acc => acc.reverse
  | fuel+1, index, v, acc =>
    if v=0 then acc.reverse else
    let a := digit v
    let next := if a=0 then acc else ⟨a,powers s index⟩::acc
    read fuel (index+1) (tail v) next

/-- All cube digits in lexicographic exponent order, with zeros omitted. -/
def table {s : ℕ} (axes : Fin s → Fin 13) : List (Term s) := read (4^s) 0 (signedRoot axes) []

end OMA.MDO4.SectionRootDigits
