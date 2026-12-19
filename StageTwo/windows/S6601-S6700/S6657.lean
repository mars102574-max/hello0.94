import Direct300.Schedule

namespace Direct300.S6657

def slice : Slice := ⟨23157666446, 23160987756, 77500945527, 77512589479, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207582 := by decide +kernel

def plan : Schedule 23157666446 23160987756 77500945527 77512589479 :=
  .leaf slice bounds.1

end Direct300.S6657
