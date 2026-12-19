import Direct300.Schedule

namespace Direct300.S6658

def slice : Slice := ⟨23160987756, 23164309043, 77512589479, 77524233426, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207581 := by decide +kernel

def plan : Schedule 23160987756 23164309043 77512589479 77524233426 :=
  .leaf slice bounds.1

end Direct300.S6658
