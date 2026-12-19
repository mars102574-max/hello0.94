import Direct300.Schedule

namespace Direct300.S0710

def slice : Slice := ⟨2745594079, 2749267462, 8256808937, 8268440908, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 229587 := by decide +kernel

def plan : Schedule 2745594079 2749267462 8256808937 8268440908 :=
  .leaf slice bounds.1

end Direct300.S0710
