import Direct300.Schedule

namespace Direct300.S8727

def slice : Slice := ⟨29990966601, 29994249379, 101603920798, 101615564749, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205174 := by decide +kernel

def plan : Schedule 29990966601 29994249379 101603920798 101615564749 :=
  .leaf slice bounds.1

end Direct300.S8727
