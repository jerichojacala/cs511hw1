import Lake
open Lake DSL

package hw1 where

lean_lib Hw1

@[default_target]
lean_exe hw1 where
  root := `Main

require mathlib from git
  "https://github.com/leanprover-community/mathlib4"
