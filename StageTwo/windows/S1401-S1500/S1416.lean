import Direct300.Schedule

namespace Direct300.S1416

def slice : Slice := ⟨5293403816, 5296963912, 16471874326, 16483519336, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222506 := by decide +kernel

def plan : Schedule 5293403816 5296963912 16471874326 16483519336 :=
  .leaf slice bounds.1

end Direct300.S1416
