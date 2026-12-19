import Direct300.Schedule

namespace Direct300.S4559

def slice : Slice := ⟨16135406011, 16138782702, 53071939673, 53083583625, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 211044 := by decide +kernel

def plan : Schedule 16135406011 16138782702 53071939673 53083583625 :=
  .leaf slice bounds.1

end Direct300.S4559
