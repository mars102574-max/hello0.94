import Direct300.Schedule

namespace Direct300.S4726

def slice : Slice := ⟨16698867129, 16702238479, 55016479225, 55028123175, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210710 := by decide +kernel

def plan : Schedule 16698867129 16702238479 55016479225 55028123175 :=
  .leaf slice bounds.1

end Direct300.S4726
