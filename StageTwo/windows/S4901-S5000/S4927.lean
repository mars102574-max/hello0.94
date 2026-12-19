import Direct300.Schedule

namespace Direct300.S4927

def slice : Slice := ⟨17375887548, 17379252735, 57356913057, 57368557006, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210325 := by decide +kernel

def plan : Schedule 17375887548 17379252735 57356913057 57368557006 :=
  .leaf slice bounds.1

end Direct300.S4927
