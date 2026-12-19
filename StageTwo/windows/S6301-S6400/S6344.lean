import Direct300.Schedule

namespace Direct300.S6344

def slice : Slice := ⟨22117015492, 22120343748, 73856389363, 73868033313, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208016 := by decide +kernel

def plan : Schedule 22117015492 22120343748 73856389363 73868033313 :=
  .leaf slice bounds.1

end Direct300.S6344
