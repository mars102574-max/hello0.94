import Direct300.Schedule

namespace Direct300.S1026

def slice : Slice := ⟨3895720357, 3899330295, 11932511336, 11944143307, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 225622 := by decide +kernel

def plan : Schedule 3895720357 3899330295 11932511336 11944143307 :=
  .leaf slice bounds.1

end Direct300.S1026
