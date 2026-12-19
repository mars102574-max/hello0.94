import Direct300.Schedule

namespace Direct300.S1255

def slice : Slice := ⟨4718642569, 4722222680, 14597027808, 14608672819, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223757 := by decide +kernel

def plan : Schedule 4718642569 4722222680 14597027808 14608672819 :=
  .leaf slice bounds.1

end Direct300.S1255
