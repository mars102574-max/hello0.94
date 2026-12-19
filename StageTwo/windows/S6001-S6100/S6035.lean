import Direct300.Schedule

namespace Direct300.S6035

def slice : Slice := ⟨21087473487, 21090808976, 70258408996, 70270052948, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208469 := by decide +kernel

def plan : Schedule 21087473487 21090808976 70258408996 70270052948 :=
  .leaf slice bounds.1

end Direct300.S6035
