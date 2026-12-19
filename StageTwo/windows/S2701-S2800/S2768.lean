import Direct300.Schedule

namespace Direct300.S2768

def slice : Slice := ⟨10025432762, 10028885588, 32215927074, 32227572084, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215802 := by decide +kernel

def plan : Schedule 10025432762 10028885588 32215927074 32227572084 :=
  .leaf slice bounds.1

end Direct300.S2768
