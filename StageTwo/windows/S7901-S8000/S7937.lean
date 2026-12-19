import Direct300.Schedule

namespace Direct300.S7937

def slice : Slice := ⟨27392362016, 27395658197, 92405200769, 92416844718, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206012 := by decide +kernel

def plan : Schedule 27392362016 27395658197 92405200769 92416844718 :=
  .leaf slice bounds.1

end Direct300.S7937
