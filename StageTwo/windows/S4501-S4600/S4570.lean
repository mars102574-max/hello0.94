import Direct300.Schedule

namespace Direct300.S4570

def slice : Slice := ⟨16172547812, 16175924144, 53200023116, 53211667067, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211021 := by decide +kernel

def plan : Schedule 16172547812 16175924144 53200023116 53211667067 :=
  .leaf slice bounds.1

end Direct300.S4570
