import Direct300.Schedule

namespace Direct300.S7753

def slice : Slice := ⟨26785557965, 26788857476, 90262714077, 90274358026, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206220 := by decide +kernel

def plan : Schedule 26785557965 26788857476 90262714077 90274358026 :=
  .leaf slice bounds.1

end Direct300.S7753
