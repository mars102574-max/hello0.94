import Direct300.Schedule

namespace Direct300.S7153

def slice : Slice := ⟨24802450171, 24805761167, 83276344434, 83287988382, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206938 := by decide +kernel

def plan : Schedule 24802450171 24805761167 83276344434 83287988382 :=
  .leaf slice bounds.1

end Direct300.S7153
