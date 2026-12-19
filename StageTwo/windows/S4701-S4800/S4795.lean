import Direct300.Schedule

namespace Direct300.S4795

def slice : Slice := ⟨16931417077, 16934786280, 55819911735, 55831555686, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210576 := by decide +kernel

def plan : Schedule 16931417077 16934786280 55819911735 55831555686 :=
  .leaf slice bounds.1

end Direct300.S4795
