import Direct300.Schedule

namespace Direct300.S4759

def slice : Slice := ⟨16810105156, 16813475475, 55400729557, 55412373506, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210645 := by decide +kernel

def plan : Schedule 16810105156 16813475475 55400729557 55412373506 :=
  .leaf slice bounds.1

end Direct300.S4759
