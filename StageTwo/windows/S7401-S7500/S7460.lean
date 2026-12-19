import Direct300.Schedule

namespace Direct300.S7460

def slice : Slice := ⟨25818000758, 25821305752, 86851036902, 86862680849, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206563 := by decide +kernel

def plan : Schedule 25818000758 25821305752 86851036902 86862680849 :=
  .leaf slice bounds.1

end Direct300.S7460
