import Direct300.Schedule

namespace Direct300.S6807

def slice : Slice := ⟨23655623141, 23658941246, 79247537938, 79259181888, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207382 := by decide +kernel

def plan : Schedule 23655623141 23658941246 79247537938 79259181888 :=
  .leaf slice bounds.1

end Direct300.S6807
