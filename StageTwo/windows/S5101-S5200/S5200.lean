import Direct300.Schedule

namespace Direct300.S5200

def slice : Slice := ⟨18293492487, 18296849728, 60535711244, 60547355192, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209828 := by decide +kernel

def plan : Schedule 18293492487 18296849728 60535711244 60547355192 :=
  .leaf slice bounds.1

end Direct300.S5200
