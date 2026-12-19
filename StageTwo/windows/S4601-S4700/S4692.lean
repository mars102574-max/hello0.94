import Direct300.Schedule

namespace Direct300.S4692

def slice : Slice := ⟨16584222525, 16587594945, 54620584947, 54632228896, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210777 := by decide +kernel

def plan : Schedule 16584222525 16587594945 54620584947 54632228896 :=
  .leaf slice bounds.1

end Direct300.S4692
