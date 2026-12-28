import SquarePacking.BoxTree
import Mathlib.Analysis.Real.Sqrt

/-!
# Exact ordered arithmetic in `ℤ[√2]`

Represents elements `a + b√2` with integer coefficients `a, b : ℤ` and gives an
exact, decidable sign test using only integer squaring.
-/

namespace SquarePacking.Check

@[ext]
structure Quad2 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Quad2

instance : Add Quad2 where
  add x y := ⟨x.a + y.a, x.b + y.b⟩

instance : Sub Quad2 where
  sub x y := ⟨x.a - y.a, x.b - y.b⟩

instance : Mul Quad2 where
  mul x y := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Neg Quad2 where
  neg x := ⟨-x.a, -x.b⟩

noncomputable def toReal (x : Quad2) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2

def pos (x : Quad2) : Bool :=
  (decide (0 < x.a) && decide (0 ≤ x.b)) ||
  (decide (0 ≤ x.a) && decide (0 < x.b)) ||
  (decide (0 < x.a) && decide (x.b < 0) && decide (2 * x.b * x.b < x.a * x.a)) ||
  (decide (x.a < 0) && decide (0 < x.b) && decide (x.a * x.a < 2 * x.b * x.b))

def nn (x : Quad2) : Bool :=
  decide (x = ⟨0, 0⟩) || pos x

private theorem sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem pos_sound {x : Quad2} (h : x.pos = true) : 0 < x.toReal := by
  have hs := sqrt2_pos
  have hsq := sqrt2_sq
  simp only [pos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [toReal]
  rcases h with (((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨⟨ha, hb⟩, hlt⟩) | ⟨⟨ha, hb⟩, hlt⟩)
  · have ha' : (0 : ℝ) < x.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ x.b := by exact_mod_cast hb
    nlinarith
  · have ha' : (0 : ℝ) ≤ x.a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < x.b := by exact_mod_cast hb
    nlinarith
  · have ha' : (0 : ℝ) < x.a := by exact_mod_cast ha
    have hb' : (x.b : ℝ) < 0 := by exact_mod_cast hb
    have hlt' : 2 * (x.b : ℝ) * x.b < (x.a : ℝ) * x.a := by exact_mod_cast hlt
    nlinarith
  · have ha' : (x.a : ℝ) < 0 := by exact_mod_cast ha
    have hb' : (0 : ℝ) < x.b := by exact_mod_cast hb
    have hlt' : (x.a : ℝ) * x.a < 2 * (x.b : ℝ) * x.b := by exact_mod_cast hlt
    have hdiff : ((x.b : ℝ) * Real.sqrt 2 + x.a) * ((x.b : ℝ) * Real.sqrt 2 - x.a) =
        2 * (x.b : ℝ) * x.b - (x.a : ℝ) * x.a := by
      linear_combination (x.b : ℝ) * x.b * hsq
    have hsum : 0 < (x.b : ℝ) * Real.sqrt 2 - x.a := by nlinarith
    have hprod : 0 < ((x.b : ℝ) * Real.sqrt 2 + x.a) * ((x.b : ℝ) * Real.sqrt 2 - x.a) := by
      linarith
    have hpos := (mul_pos_iff_of_pos_right hsum).mp hprod
    linarith

theorem nn_sound {x : Quad2} (h : x.nn = true) : 0 ≤ x.toReal := by
  rcases Bool.or_eq_true_iff.mp h with hz | hp
  · have he : x = ⟨0, 0⟩ := of_decide_eq_true hz
    simp [he, toReal]
  · exact (pos_sound hp).le

theorem toReal_add (x y : Quad2) : (x + y).toReal = x.toReal + y.toReal := by
  change ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * Real.sqrt 2 = _
  simp only [toReal, Int.cast_add]; ring

theorem toReal_sub (x y : Quad2) : (x - y).toReal = x.toReal - y.toReal := by
  change ((x.a - y.a : ℤ) : ℝ) + ((x.b - y.b : ℤ) : ℝ) * Real.sqrt 2 = _
  simp only [toReal, Int.cast_sub]; ring

theorem toReal_mul (x y : Quad2) : (x * y).toReal = x.toReal * y.toReal := by
  have hsq := sqrt2_sq
  change ((x.a * y.a + 2 * x.b * y.b : ℤ) : ℝ) + ((x.a * y.b + x.b * y.a : ℤ) : ℝ) * Real.sqrt 2 = _
  simp only [toReal, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination -(x.b : ℝ) * y.b * hsq

theorem toReal_neg (x : Quad2) : (-x).toReal = -x.toReal := by
  change ((-x.a : ℤ) : ℝ) + ((-x.b : ℤ) : ℝ) * Real.sqrt 2 = _
  simp only [toReal, Int.cast_neg]; ring

end Quad2

def quad2Tests : OrderTest Quad2 where
  pos := Quad2.pos
  nn := Quad2.nn
  eq x y := decide (x = y)
  le x y := Quad2.nn (y - x)

noncomputable def quad2Sound : Sound quad2Tests where
  val := Quad2.toReal
  add := Quad2.toReal_add
  sub := Quad2.toReal_sub
  mul := Quad2.toReal_mul
  neg := Quad2.toReal_neg
  pos h := Quad2.pos_sound h
  nn h := Quad2.nn_sound h
  eq h := congrArg Quad2.toReal (of_decide_eq_true h)
  le h := by
    have := Quad2.nn_sound h
    rw [Quad2.toReal_sub] at this
    linarith

/-- Certify a `ℚ(√2)` packing of `n` unit squares inside `[0, (a + b√2) / d]²`. -/
theorem treeSqrt2 {n : ℕ} {a b d : ℤ} (t : BoxTree (Pose Quad2))
    (h : Pose.treeTest quad2Tests (fun z => ⟨z, 0⟩) ⟨a, b⟩ ⟨d, 0⟩ n t) :
    SquareFeasible n (((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ)) := by
  have hf := Pose.tree_sound quad2Sound (fun z => by simp [quad2Sound, Quad2.toReal]) h
  simpa [quad2Sound, Quad2.toReal] using hf

/-- Integer criterion for `((a + b√2) / d) < p / q`. -/
theorem sqrt2_bound_lt {a b d p q : ℤ}
    (hd : 0 < d) (hq : 0 < q) (hb : 0 ≤ b)
    (hrhs : 0 ≤ p * d - a * q)
    (hsq : 2 * (b * q) ^ 2 < (p * d - a * q) ^ 2) :
    ((a : ℝ) + (b : ℝ) * Real.sqrt 2) / (d : ℝ) < (p : ℝ) / (q : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hd' hq']
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hrhs' : (0 : ℝ) ≤ (p : ℝ) * d - (a : ℝ) * q := by exact_mod_cast hrhs
  have hsq' : 2 * ((b : ℝ) * q) ^ 2 < ((p : ℝ) * d - (a : ℝ) * q) ^ 2 := by exact_mod_cast hsq
  have h2 := Quad2.sqrt2_sq
  have hsq_lt : ((b : ℝ) * q * Real.sqrt 2) ^ 2 < ((p : ℝ) * d - a * q) ^ 2 := by
    calc ((b : ℝ) * q * Real.sqrt 2) ^ 2
        = 2 * ((b : ℝ) * q) ^ 2 := by linear_combination ((b : ℝ) * q) ^ 2 * h2
      _ < ((p : ℝ) * d - a * q) ^ 2 := hsq'
  have hlt := lt_of_pow_lt_pow_left₀ 2 hrhs' hsq_lt
  linarith

end SquarePacking.Check
