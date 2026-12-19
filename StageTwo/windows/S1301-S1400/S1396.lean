import Direct300.Schedule

namespace Direct300.S1396

def slice : Slice := ⟨5222177314, 5225739757, 16238974138, 16250619147, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222653 := by decide +kernel

def plan : Schedule 5222177314 5225739757 16238974138 16250619147 :=
  .leaf slice bounds.1

end Direct300.S1396
