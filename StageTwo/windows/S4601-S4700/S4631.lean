import Direct300.Schedule

namespace Direct300.S4631

def slice : Slice := ⟨16378444827, 16381819189, 53910304032, 53921947981, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210898 := by decide +kernel

def plan : Schedule 16378444827 16381819189 53910304032 53921947981 :=
  .leaf slice bounds.1

end Direct300.S4631
