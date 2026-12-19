import Direct300.Schedule

namespace Direct300.S7152

def slice : Slice := ⟨24799139155, 24802450171, 83264700486, 83276344434, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206939 := by decide +kernel

def plan : Schedule 24799139155 24802450171 83264700486 83276344434 :=
  .leaf slice bounds.1

end Direct300.S7152
