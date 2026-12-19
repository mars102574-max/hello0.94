import Direct300.Schedule

namespace Direct300.S7560

def slice : Slice := ⟨26148406059, 26151709156, 88015431842, 88027075791, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206444 := by decide +kernel

def plan : Schedule 26148406059 26151709156 88015431842 88027075791 :=
  .leaf slice bounds.1

end Direct300.S7560
