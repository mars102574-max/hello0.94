import Direct300.Schedule

namespace Direct300.S8279

def slice : Slice := ⟨28518629871, 28521920079, 96387431464, 96399075412, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205638 := by decide +kernel

def plan : Schedule 28518629871 28521920079 96387431464 96399075412 :=
  .leaf slice bounds.1

end Direct300.S8279
