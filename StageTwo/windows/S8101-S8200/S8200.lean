import Direct300.Schedule

namespace Direct300.S8200

def slice : Slice := ⟨28258649261, 28261940825, 95467559462, 95479203410, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205723 := by decide +kernel

def plan : Schedule 28258649261 28261940825 95467559462 95479203410 :=
  .leaf slice bounds.1

end Direct300.S8200
