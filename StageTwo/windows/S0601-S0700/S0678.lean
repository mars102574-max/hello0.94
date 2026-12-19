import Direct300.Schedule

namespace Direct300.S0678

def slice : Slice := ⟨2627913273, 2631594756, 7884585908, 7896217879, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230093 := by decide +kernel

def plan : Schedule 2627913273 2631594756 7884585908 7896217879 :=
  .leaf slice bounds.1

end Direct300.S0678
