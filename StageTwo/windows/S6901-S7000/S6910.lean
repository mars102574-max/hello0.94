import Direct300.Schedule

namespace Direct300.S6910

def slice : Slice := ⟨23997277664, 24000593612, 80446864730, 80458508677, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207247 := by decide +kernel

def plan : Schedule 23997277664 24000593612 80446864730 80458508677 :=
  .leaf slice bounds.1

end Direct300.S6910
