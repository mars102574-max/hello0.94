import Direct300.Schedule

namespace Direct300.S8728

def slice : Slice := ⟨29994249379, 29997532140, 101615564749, 101627208698, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205173 := by decide +kernel

def plan : Schedule 29994249379 29997532140 101615564749 101627208698 :=
  .leaf slice bounds.1

end Direct300.S8728
