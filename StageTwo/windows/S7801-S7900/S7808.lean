import Direct300.Schedule

namespace Direct300.S7808

def slice : Slice := ⟨26967003923, 26970302429, 90903131296, 90914775242, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206157 := by decide +kernel

def plan : Schedule 26967003923 26970302429 90903131296 90914775242 :=
  .leaf slice bounds.1

end Direct300.S7808
