import Direct300.Schedule

namespace Direct300.S5222

def slice : Slice := ⟨18367345277, 18370701898, 60791878130, 60803522080, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209789 := by decide +kernel

def plan : Schedule 18367345277 18370701898 60791878130 60803522080 :=
  .leaf slice bounds.1

end Direct300.S5222
