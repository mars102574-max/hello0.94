import Direct300.Schedule

namespace Direct300.S6800

def slice : Slice := ⟨23632395816, 23635714069, 79166030293, 79177674243, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207391 := by decide +kernel

def plan : Schedule 23632395816 23635714069 79166030293 79177674243 :=
  .leaf slice bounds.1

end Direct300.S6800
