import Direct300.Schedule

namespace Direct300.S7617

def slice : Slice := ⟨26336652613, 26339954641, 88679136958, 88690780908, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206377 := by decide +kernel

def plan : Schedule 26336652613 26339954641 88679136958 88690780908 :=
  .leaf slice bounds.1

end Direct300.S7617
