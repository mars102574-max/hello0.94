import Direct300.Schedule

namespace Direct300.S8582

def slice : Slice := ⟨29514792189, 29518077326, 99915548134, 99927192084, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205322 := by decide +kernel

def plan : Schedule 29514792189 29518077326 99915548134 99927192084 :=
  .leaf slice bounds.1

end Direct300.S8582
