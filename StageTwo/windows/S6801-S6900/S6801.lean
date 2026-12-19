import Direct300.Schedule

namespace Direct300.S6801

def slice : Slice := ⟨23635714069, 23639032300, 79177674243, 79189318191, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207390 := by decide +kernel

def plan : Schedule 23635714069 23639032300 79177674243 79189318191 :=
  .leaf slice bounds.1

end Direct300.S6801
