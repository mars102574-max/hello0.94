import Direct300.Schedule

namespace Direct300.S9110

def slice : Slice := ⟨31247109192, 31250385937, 106063553420, 106075197369, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204797 := by decide +kernel

def plan : Schedule 31247109192 31250385937 106063553420 106075197369 :=
  .leaf slice bounds.1

end Direct300.S9110
