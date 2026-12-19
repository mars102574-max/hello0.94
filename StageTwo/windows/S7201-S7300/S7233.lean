import Direct300.Schedule

namespace Direct300.S7233

def slice : Slice := ⟨25067266921, 25070576327, 84207860386, 84219504337, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206838 := by decide +kernel

def plan : Schedule 25067266921 25070576327 84207860386 84219504337 :=
  .leaf slice bounds.1

end Direct300.S7233
