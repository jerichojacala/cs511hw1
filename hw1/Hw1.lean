-- import Hw1.Basic
-- This module serves as the root of the `Hw1` library.
-- Import modules here that should be built as part of the library.

import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
-- import Library.Basic

-- math2001_init

/-! # CS 511 Homework 1 -/

-- exercise 1
example (w : ℚ) (h : 3 * w + 1 = 4) : w = 1 := by
  calc
    w = (3*w + 1)/3 - 1/3 := by ring
    _ = (4/3) - 1/3       := by rw [h]
    _ = 1                 := by ring


-- exercise 2
example {a b : ℚ} (h1 : a - 3 = 2 * b) : a ^ 2 - a + 3 = 4 * b ^ 2 + 10 * b + 9 := by
  calc
    a ^ 2 -a + 3 = ((a - 3) ^ 2 + 6 * a - 9) - a + 3 := by ring
    _ = (a - 3) ^ 2 + 5 * a - 6 := by ring
    _ = (a - 3) ^ 2 + 5 * ((a - 3) + 3) - 6 := by ring
    _ = (a - 3) ^ 2 + 5 * (a - 3) + 9 := by ring
    _ = (2 * b) ^ 2 + 5 * (2 * b) + 9 := by rw [h1]
    _ = 4 * b ^ 2 + 10 * b + 9 := by ring


-- problem 1 (1.3.11)
example {a b c : ℚ} (h1 : a + 2 * b + 3 * c = 7) (h2 : b + 2 * c = 3) (h3 : c = 1) : a = 2 :=
  calc
    a = (a + 2 * b + 3 * c) - (2 * b + 3 * c) := by ring
    _ = 7 - (2 * b + 3 * c) := by rw[h1]
    _ = 7 - (b + (b + 2 * c) + c) := by ring
    _ = 7 - (b + 3 + c) := by rw [h2]
    _ = 7 - (((b + 2 * c) + 3) - c) := by ring
    _ = 7 - (((3) + 3) - c) := by rw [h2]
    _ = 7 - ((6) - c) := by ring
    _ = 7 - (6 - 1) := by rw [h3]
    _ = 2 := by ring
