import Direct300.Schedule

namespace Direct300.S7623

def slice : Slice := ⟨26356464499, 26359766415, 88749000653, 88760644603, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206370 := by decide +kernel

def plan : Schedule 26356464499 26359766415 88749000653 88760644603 :=
  .leaf slice bounds.1

end Direct300.S7623
