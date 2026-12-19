import Direct300.Schedule

namespace Direct300.S4529

def slice : Slice := ⟨16034090102, 16037467774, 52722621193, 52734265143, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211105 := by decide +kernel

def plan : Schedule 16034090102 16037467774 52722621193 52734265143 :=
  .leaf slice bounds.1

end Direct300.S4529
