import Direct300.Schedule

namespace Direct300.S8228

def slice : Slice := ⟨28350806546, 28354097628, 95793590047, 95805233995, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205693 := by decide +kernel

def plan : Schedule 28350806546 28354097628 95793590047 95805233995 :=
  .leaf slice bounds.1

end Direct300.S8228
