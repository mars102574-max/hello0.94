import Direct300.Schedule

namespace Direct300.S9279

def slice : Slice := ⟨31800662079, 31803936249, 108031380869, 108043024818, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204636 := by decide +kernel

def plan : Schedule 31800662079 31803936249 108031380869 108043024818 :=
  .leaf slice bounds.1

end Direct300.S9279
