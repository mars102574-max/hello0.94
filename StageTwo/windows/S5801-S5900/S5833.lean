import Direct300.Schedule

namespace Direct300.S5833

def slice : Slice := ⟨20413205626, 20416546063, 67906331220, 67917975168, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208778 := by decide +kernel

def plan : Schedule 20413205626 20416546063 67906331220 67917975168 :=
  .leaf slice bounds.1

end Direct300.S5833
