import Direct300.Schedule

namespace Direct300.S7618

def slice : Slice := ⟨26339954641, 26343256650, 88690780908, 88702424857, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206376 := by decide +kernel

def plan : Schedule 26339954641 26343256650 88690780908 88702424857 :=
  .leaf slice bounds.1

end Direct300.S7618
