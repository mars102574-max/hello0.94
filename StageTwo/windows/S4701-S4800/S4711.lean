import Direct300.Schedule

namespace Direct300.S4711

def slice : Slice := ⟨16648293114, 16651664935, 54841819986, 54853463935, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210739 := by decide +kernel

def plan : Schedule 16648293114 16651664935 54841819986 54853463935 :=
  .leaf slice bounds.1

end Direct300.S4711
