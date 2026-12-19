import Direct300.Schedule

namespace Direct300.S2653

def slice : Slice := ⟨9627977738, 9631437166, 30876750989, 30888395997, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216215 := by decide +kernel

def plan : Schedule 9627977738 9631437166 30876750989 30888395997 :=
  .leaf slice bounds.1

end Direct300.S2653
