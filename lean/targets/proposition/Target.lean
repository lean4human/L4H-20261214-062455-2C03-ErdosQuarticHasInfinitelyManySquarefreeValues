import Mathlib

def wishpool_target_prop : Prop := (
{n : ℕ | Squarefree (n ^ 4 + 2)}.Infinite
)
