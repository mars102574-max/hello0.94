import Direct300.Schedule

namespace Direct300.S6054

def slice : Slice := ⟨21150843658, 21154178690, 70479644037, 70491287986, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208440 := by decide +kernel

def plan : Schedule 21150843658 21154178690 70479644037 70491287986 :=
  .leaf slice bounds.1

end Direct300.S6054
