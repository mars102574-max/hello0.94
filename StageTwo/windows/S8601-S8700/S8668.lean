import Direct300.Schedule

namespace Direct300.S8668

def slice : Slice := ⟨29797254129, 29800537861, 100916927784, 100928571733, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205234 := by decide +kernel

def plan : Schedule 29797254129 29800537861 100916927784 100928571733 :=
  .leaf slice bounds.1

end Direct300.S8668
