import Direct300.Schedule

namespace Direct300.S7712

def slice : Slice := ⟨26650262200, 26653562465, 89785312150, 89796956100, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206267 := by decide +kernel

def plan : Schedule 26650262200 26653562465 89785312150 89796956100 :=
  .leaf slice bounds.1

end Direct300.S7712
