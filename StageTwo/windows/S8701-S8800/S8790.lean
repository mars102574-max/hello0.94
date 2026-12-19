import Direct300.Schedule

namespace Direct300.S8790

def slice : Slice := ⟨30197750170, 30201031936, 102337489612, 102349133561, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205111 := by decide +kernel

def plan : Schedule 30197750170 30201031936 102337489612 102349133561 :=
  .leaf slice bounds.1

end Direct300.S8790
