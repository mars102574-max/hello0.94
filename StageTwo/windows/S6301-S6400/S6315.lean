import Direct300.Schedule

namespace Direct300.S6315

def slice : Slice := ⟨22020486145, 22023815064, 73518714830, 73530358782, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208058 := by decide +kernel

def plan : Schedule 22020486145 22023815064 73518714830 73530358782 :=
  .leaf slice bounds.1

end Direct300.S6315
