import Direct300.Schedule

namespace Direct300.S4734

def slice : Slice := ⟨16725837050, 16729208149, 55109630820, 55121274769, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210694 := by decide +kernel

def plan : Schedule 16725837050 16729208149 55109630820 55121274769 :=
  .leaf slice bounds.1

end Direct300.S4734
