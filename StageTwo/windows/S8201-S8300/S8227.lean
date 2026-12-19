import Direct300.Schedule

namespace Direct300.S8227

def slice : Slice := ⟨28347515446, 28350806546, 95781946094, 95793590047, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205694 := by decide +kernel

def plan : Schedule 28347515446 28350806546 95781946094 95793590047 :=
  .leaf slice bounds.1

end Direct300.S8227
