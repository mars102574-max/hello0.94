import Direct300.Schedule

namespace Direct300.S4066

def slice : Slice := ⟨14466467301, 14469861401, 47331149310, 47342794322, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 212132 := by decide +kernel

def plan : Schedule 14466467301 14469861401 47331149310 47342794322 :=
  .leaf slice bounds.1

end Direct300.S4066
