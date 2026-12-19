import Direct300.Schedule

namespace Direct300.S4596

def slice : Slice := ⟨16260321896, 16263697385, 53502765804, 53514409754, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210969 := by decide +kernel

def plan : Schedule 16260321896 16263697385 53502765804 53514409754 :=
  .leaf slice bounds.1

end Direct300.S4596
