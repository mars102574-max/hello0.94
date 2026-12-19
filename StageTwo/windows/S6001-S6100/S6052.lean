import Direct300.Schedule

namespace Direct300.S6052

def slice : Slice := ⟨21144173522, 21147508602, 70456356139, 70468000088, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208443 := by decide +kernel

def plan : Schedule 21144173522 21147508602 70456356139 70468000088 :=
  .leaf slice bounds.1

end Direct300.S6052
