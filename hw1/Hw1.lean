-- This module serves as the root of the `Hw1` library.
-- Import modules here that should be built as part of the library.

import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

example (w : ℚ) (h : 3 * w + 1 = 4) : w = 1 := by
  calc
    w = (3*w + 1)/3 - 1/3 := by
      -- justify algebra: multiply both sides by 1/3 safely
      field_simp
    _ = (4/3) - 1/3       := by rw [h]
    _ = 1                 := by norm_num
