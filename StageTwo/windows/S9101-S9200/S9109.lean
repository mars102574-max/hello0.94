import Direct300.Schedule

namespace Direct300.S9109

def slice : Slice := ⟨31243832432, 31247109192, 106051909472, 106063553420, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204798 := by decide +kernel

def plan : Schedule 31243832432 31247109192 106051909472 106063553420 :=
  .leaf slice bounds.1

end Direct300.S9109
